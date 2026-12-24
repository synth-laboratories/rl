import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Bound
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

namespace FrontierRL.SuccessorCE437

noncomputable section

-- ============================================================================
-- Section 1: Finite Tabular Model, Discrete Process, and Core Expectations
-- ============================================================================

abbrev Row (nX nA : ℕ) := Fin nX × Fin nA
abbrev Logits (nX nA : ℕ) := Row nX nA → Fin nX → ℝ
abbrev DistMat (nX nA : ℕ) := Row nX nA → Fin nX → ℝ
abbrev RowOutcome (nX nA : ℕ) := Row nX nA × Fin nX
abbrev StepOutcome (nX nA : ℕ) := Row nX nA → RowOutcome nX nA

def indicator {α : Type*} [DecidableEq α] (x y : α) : ℝ :=
  if x = y then 1 else 0

structure TabularInstance (nX nA : ℕ) where
  hnX : 0 < nX
  hnA : 0 < nA
  P : Row nX nA → Fin nX → ℝ
  hP_nonneg : ∀ r y, 0 ≤ P r y
  hP_sum : ∀ r, ∑ y : Fin nX, P r y = 1
  π : Fin nX → Fin nA → ℝ
  hπ_nonneg : ∀ x a, 0 ≤ π x a
  hπ_sum : ∀ x, ∑ a : Fin nA, π x a = 1
  γ : ℝ
  hγ_pos : 0 < γ
  hγ_lt : γ < 1
  φ₀ : Logits nX nA
  c : ℝ
  hc_pos : 0 < c
  b : ℝ
  hb_gt : (1 / 2 : ℝ) < b
  hb_lt : b < 1

variable {nX nA : ℕ}

def Q (M : TabularInstance nX nA) (r r' : Row nX nA) : ℝ :=
  M.P r r'.1 * M.π r'.1 r'.2

def stepSize (M : TabularInstance nX nA) (k : ℕ) : ℝ :=
  M.c * ((k + 1 : ℝ) ^ (-M.b))

def Gamma (M : TabularInstance nX nA) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, stepSize M j

def softmax {m : ℕ} (v : Fin m → ℝ) (y : Fin m) : ℝ :=
  Real.exp (v y) / ∑ z : Fin m, Real.exp (v z)

def softmaxRowwise (φ : Logits nX nA) : DistMat nX nA :=
  fun r => softmax (φ r)

def Pstep (M : TabularInstance nX nA) : ℕ → Row nX nA → Fin nX → ℝ
  | 0 => M.P
  | t + 1 => fun r y => ∑ r' : Row nX nA, Q M r r' * Pstep M t r' y

def geomMass (M : TabularInstance nX nA) (t : ℕ) : ℝ :=
  (1 - M.γ) * M.γ ^ t

def muStar (M : TabularInstance nX nA) (r : Row nX nA) (y : Fin nX) : ℝ :=
  ∑' t : ℕ, geomMass M t * Pstep M t r y

def bellmanOp (M : TabularInstance nX nA) (μ : DistMat nX nA) : DistMat nX nA :=
  fun r y => (1 - M.γ) * M.P r y + M.γ * ∑ r' : Row nX nA, Q M r r' * μ r' y

def rowOutcomeProb (M : TabularInstance nX nA) (φ : Logits nX nA)
    (r : Row nX nA) (o : RowOutcome nX nA) : ℝ :=
  Q M r o.1 * softmax (φ o.1) o.2

def stepProb (M : TabularInstance nX nA) (φ : Logits nX nA)
    (ω : StepOutcome nX nA) : ℝ :=
  ∏ r : Row nX nA, rowOutcomeProb M φ r (ω r)

def stepUpdate (M : TabularInstance nX nA) (j : ℕ) (φ : Logits nX nA)
    (ω : StepOutcome nX nA) : Logits nX nA :=
  fun r y =>
    φ r y + stepSize M j *
      ((1 - M.γ) * indicator (ω r).1.1 y + M.γ * indicator (ω r).2 y - softmax (φ r) y)

def Path (nX nA : ℕ) : ℕ → Type
  | 0 => Unit
  | k + 1 => Path nX nA k × StepOutcome nX nA

instance instFintypePath : ∀ k : ℕ, Fintype (Path nX nA k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 =>
      letI : Fintype (Path nX nA k) := instFintypePath k
      inferInstanceAs (Fintype (Path nX nA k × StepOutcome nX nA))

def phiAt (M : TabularInstance nX nA) : ∀ {k : ℕ}, Path nX nA k → Logits nX nA
  | 0, _ => M.φ₀
  | k + 1, (h, ω) => stepUpdate M k (phiAt M h) ω

def muAt (M : TabularInstance nX nA) {k : ℕ} (p : Path nX nA k) : DistMat nX nA :=
  softmaxRowwise (phiAt M p)

def pathProb (M : TabularInstance nX nA) : ∀ {k : ℕ}, Path nX nA k → ℝ
  | 0, _ => 1
  | _ + 1, (h, ω) => pathProb M h * stepProb M (phiAt M h) ω

def prefixPath : ∀ {j k : ℕ}, j ≤ k → Path nX nA k → Path nX nA j
  | j, 0, h, p => by
      have hj : j = 0 := Nat.le_zero.mp h
      subst hj
      exact p
  | j, k + 1, h, p =>
      if hjk : j = k + 1 then
        hjk ▸ p
      else
        prefixPath (Nat.lt_succ_iff.mp (lt_of_le_of_ne h hjk)) p.1

def expAt (M : TabularInstance nX nA) (k : ℕ) (f : Path nX nA k → ℝ) : ℝ :=
  ∑ p : Path nX nA k, pathProb M p * f p

def probAt (M : TabularInstance nX nA) (k : ℕ) (E : Path nX nA k → Prop) : ℝ :=
  expAt M k (fun p => by classical exact if E p then 1 else 0)

def condExp (M : TabularInstance nX nA) (φ : Logits nX nA)
    (f : StepOutcome nX nA → ℝ) : ℝ :=
  ∑ ω : StepOutcome nX nA, stepProb M φ ω * f ω

def rowL2Sq {m : ℕ} (u v : Fin m → ℝ) : ℝ :=
  ∑ y : Fin m, (u y - v y) ^ 2

def rowL1 {m : ℕ} (u v : Fin m → ℝ) : ℝ :=
  ∑ y : Fin m, |u y - v y|

def totalErr (M : TabularInstance nX nA) (k : ℕ) : ℝ :=
  expAt M k (fun p => ∑ r : Row nX nA, rowL2Sq (muAt M p r) (muStar M r))

def rowZeroErr (M : TabularInstance nX nA) (r : Row nX nA) (k : ℕ) : ℝ :=
  expAt M k (fun p => ∑ z : Fin nX, if muStar M r z = 0 then (muAt M p r z) ^ 2 else 0)

def zeroErr (M : TabularInstance nX nA) (k : ℕ) : ℝ :=
  expAt M k (fun p => ∑ r : Row nX nA, ∑ z : Fin nX,
    if muStar M r z = 0 then (muAt M p r z) ^ 2 else 0)

def HasZeroTarget (M : TabularInstance nX nA) : Prop :=
  ∃ r : Row nX nA, ∃ z : Fin nX, muStar M r z = 0

def backupVar (M : TabularInstance nX nA) (μ : DistMat nX nA)
    (r : Row nX nA) (v : Fin nX → ℝ) : ℝ :=
  ∑ o : RowOutcome nX nA,
    Q M r o.1 * μ o.1 o.2 *
      ((1 - M.γ) * v o.1.1 + M.γ * v o.2 - ∑ y : Fin nX, bellmanOp M μ r y * v y) ^ 2

def HasBackupVariance (M : TabularInstance nX nA) : Prop :=
  ∃ r : Row nX nA, ∃ v : Fin nX → ℝ, backupVar M (muStar M) r v ≠ 0

def IsBigO (f g : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K, f k ≤ C * g k

def IsBigOmega (f g : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k ≥ K, c * g k ≤ f k

def IsTheta (f g : ℕ → ℝ) : Prop :=
  IsBigOmega f g ∧ IsBigO f g

def IsSuperPolySmall (f : ℕ → ℝ) : Prop :=
  ∀ p : ℝ, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, f k ≤ ε * (k : ℝ) ^ (-p)

-- Basic properties of Q, softmax, stepSize, pathProb, and expectations

lemma Q_nonneg (M : TabularInstance nX nA) (r r' : Row nX nA) : 0 ≤ Q M r r' :=
  mul_nonneg (M.hP_nonneg r r'.1) (M.hπ_nonneg r'.1 r'.2)

lemma Q_sum (M : TabularInstance nX nA) (r : Row nX nA) :
    ∑ r' : Row nX nA, Q M r r' = 1 := by
  unfold Q
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, M.hπ_sum, mul_one]
  exact M.hP_sum r

lemma Q_le_one (M : TabularInstance nX nA) (r r' : Row nX nA) : Q M r r' ≤ 1 := by
  rw [← Q_sum M r]
  exact Finset.single_le_sum (fun x _ => Q_nonneg M r x) (Finset.mem_univ r')

lemma P_le_one (M : TabularInstance nX nA) (r : Row nX nA) (y : Fin nX) : M.P r y ≤ 1 := by
  rw [← M.hP_sum r]
  exact Finset.single_le_sum (fun z _ => M.hP_nonneg r z) (Finset.mem_univ y)

lemma π_le_one (M : TabularInstance nX nA) (x : Fin nX) (a : Fin nA) : M.π x a ≤ 1 := by
  rw [← M.hπ_sum x]
  exact Finset.single_le_sum (fun z _ => M.hπ_nonneg x z) (Finset.mem_univ a)

lemma softmax_denom_pos {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) :
    0 < ∑ z : Fin m, Real.exp (v z) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact Finset.sum_pos (fun z _ => Real.exp_pos (v z)) Finset.univ_nonempty

lemma softmax_pos {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) (y : Fin m) :
    0 < softmax v y :=
  div_pos (Real.exp_pos (v y)) (softmax_denom_pos hm v)

lemma softmax_nonneg {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) (y : Fin m) :
    0 ≤ softmax v y :=
  (softmax_pos hm v y).le

lemma softmax_sum {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) :
    ∑ y : Fin m, softmax v y = 1 := by
  unfold softmax
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_inv_cancel₀ (softmax_denom_pos hm v).ne']

lemma softmax_le_one {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) (y : Fin m) :
    softmax v y ≤ 1 := by
  rw [← softmax_sum hm v]
  exact Finset.single_le_sum (fun z _ => softmax_nonneg hm v z) (Finset.mem_univ y)

lemma stepSize_pos (M : TabularInstance nX nA) (k : ℕ) : 0 < stepSize M k := by
  unfold stepSize
  have h1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  exact mul_pos M.hc_pos (Real.rpow_pos_of_pos h1 (-M.b))

lemma stepSize_nonneg (M : TabularInstance nX nA) (k : ℕ) : 0 ≤ stepSize M k :=
  (stepSize_pos M k).le

lemma stepSize_le_c (M : TabularInstance nX nA) (k : ℕ) : stepSize M k ≤ M.c := by
  unfold stepSize
  have h1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2 : ((k + 1 : ℝ) ^ (-M.b)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [M.hb_gt])
  nlinarith [M.hc_pos]

lemma stepSize_antitone (M : TabularInstance nX nA) {i j : ℕ} (hij : i ≤ j) :
    stepSize M j ≤ stepSize M i := by
  unfold stepSize
  have hi : (0 : ℝ) < (i + 1 : ℝ) := by positivity
  have hle : (i + 1 : ℝ) ≤ (j + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hij
  have hpow : (j + 1 : ℝ) ^ (-M.b) ≤ (i + 1 : ℝ) ^ (-M.b) :=
    Real.rpow_le_rpow_of_nonpos hi hle (by linarith [M.hb_gt])
  exact mul_le_mul_of_nonneg_left hpow M.hc_pos.le

lemma Gamma_nonneg (M : TabularInstance nX nA) (k : ℕ) : 0 ≤ Gamma M k :=
  Finset.sum_nonneg (fun j _ => stepSize_nonneg M j)

lemma rowOutcomeProb_nonneg (M : TabularInstance nX nA) (φ : Logits nX nA)
    (r : Row nX nA) (o : RowOutcome nX nA) : 0 ≤ rowOutcomeProb M φ r o :=
  mul_nonneg (Q_nonneg M r o.1) (softmax_nonneg M.hnX (φ o.1) o.2)

lemma rowOutcomeProb_sum (M : TabularInstance nX nA) (φ : Logits nX nA)
    (r : Row nX nA) : ∑ o : RowOutcome nX nA, rowOutcomeProb M φ r o = 1 := by
  unfold rowOutcomeProb
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, softmax_sum M.hnX, mul_one]
  exact Q_sum M r

lemma stepProb_nonneg (M : TabularInstance nX nA) (φ : Logits nX nA)
    (ω : StepOutcome nX nA) : 0 ≤ stepProb M φ ω :=
  Finset.prod_nonneg (fun r _ => rowOutcomeProb_nonneg M φ r (ω r))

lemma stepProb_sum (M : TabularInstance nX nA) (φ : Logits nX nA) :
    ∑ ω : StepOutcome nX nA, stepProb M φ ω = 1 := by
  unfold stepProb
  rw [← Fintype.prod_sum]
  simp_rw [rowOutcomeProb_sum M φ]
  simp

lemma condExp_const (M : TabularInstance nX nA) (φ : Logits nX nA) (a : ℝ) :
    condExp M φ (fun _ => a) = a := by
  unfold condExp
  rw [← Finset.sum_mul, stepProb_sum M φ, one_mul]

lemma condExp_add (M : TabularInstance nX nA) (φ : Logits nX nA)
    (f g : StepOutcome nX nA → ℝ) :
    condExp M φ (fun ω => f ω + g ω) = condExp M φ f + condExp M φ g := by
  unfold condExp
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma condExp_sub (M : TabularInstance nX nA) (φ : Logits nX nA)
    (f g : StepOutcome nX nA → ℝ) :
    condExp M φ (fun ω => f ω - g ω) = condExp M φ f - condExp M φ g := by
  unfold condExp
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma condExp_const_mul (M : TabularInstance nX nA) (φ : Logits nX nA)
    (a : ℝ) (f : StepOutcome nX nA → ℝ) :
    condExp M φ (fun ω => a * f ω) = a * condExp M φ f := by
  unfold condExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => by ring)

lemma condExp_sum {ι : Type*} (M : TabularInstance nX nA) (φ : Logits nX nA)
    (s : Finset ι) (f : ι → StepOutcome nX nA → ℝ) :
    condExp M φ (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, condExp M φ (f i) := by
  unfold condExp
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma condExp_mono (M : TabularInstance nX nA) (φ : Logits nX nA)
    {f g : StepOutcome nX nA → ℝ}
    (h : ∀ ω, 0 < stepProb M φ ω → f ω ≤ g ω) :
    condExp M φ f ≤ condExp M φ g := by
  unfold condExp
  refine Finset.sum_le_sum (fun ω _ => ?_)
  rcases eq_or_lt_of_le (stepProb_nonneg M φ ω) with h0 | hpos
  · rw [← h0]; simp
  · exact mul_le_mul_of_nonneg_left (h ω hpos) hpos.le

lemma condExp_row_marginal (M : TabularInstance nX nA) (φ : Logits nX nA)
    (r₀ : Row nX nA) (g : RowOutcome nX nA → ℝ) :
    condExp M φ (fun ω => g (ω r₀)) =
      ∑ o : RowOutcome nX nA, rowOutcomeProb M φ r₀ o * g o := by
  unfold condExp stepProb
  have hrewrite : ∀ ω : StepOutcome nX nA,
      (∏ r : Row nX nA, rowOutcomeProb M φ r (ω r)) * g (ω r₀) =
        ∏ r : Row nX nA,
          if r = r₀ then rowOutcomeProb M φ r (ω r) * g (ω r)
          else rowOutcomeProb M φ r (ω r) := by
    intro ω
    rw [← Finset.mul_prod_erase Finset.univ (fun r => rowOutcomeProb M φ r (ω r)) (Finset.mem_univ r₀)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun r => if r = r₀ then rowOutcomeProb M φ r (ω r) * g (ω r)
                else rowOutcomeProb M φ r (ω r))
      (Finset.mem_univ r₀)]
    simp only [↓reduceIte]
    have herase : ∏ r ∈ Finset.univ.erase r₀,
        (if r = r₀ then rowOutcomeProb M φ r (ω r) * g (ω r)
         else rowOutcomeProb M φ r (ω r)) =
        ∏ r ∈ Finset.univ.erase r₀, rowOutcomeProb M φ r (ω r) := by
      refine Finset.prod_congr rfl (fun r hr => ?_)
      simp [Finset.ne_of_mem_erase hr]
    rw [herase]
    ring
  simp_rw [hrewrite]
  have hps := Fintype.prod_sum
    (fun (r : Row nX nA) (o : RowOutcome nX nA) =>
      if r = r₀ then rowOutcomeProb M φ r o * g o else rowOutcomeProb M φ r o)
  rw [← hps]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
  simp only [↓reduceIte]
  have hones : ∏ r ∈ Finset.univ.erase r₀,
      ∑ o : RowOutcome nX nA,
        (if r = r₀ then rowOutcomeProb M φ r o * g o else rowOutcomeProb M φ r o) = 1 := by
    refine Finset.prod_eq_one (fun r hr => ?_)
    have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
    simp only [hne, ↓reduceIte]
    exact rowOutcomeProb_sum M φ r
  rw [hones, mul_one]

lemma pathProb_nonneg (M : TabularInstance nX nA) :
    ∀ {k : ℕ} (p : Path nX nA k), 0 ≤ pathProb M p
  | 0, _ => by simp [pathProb]
  | _ + 1, (h, ω) => mul_nonneg (pathProb_nonneg M h) (stepProb_nonneg M (phiAt M h) ω)

lemma pathProb_sum (M : TabularInstance nX nA) :
    ∀ k : ℕ, ∑ p : Path nX nA k, pathProb M p = 1
  | 0 => by simp [pathProb, Path]
  | k + 1 => by
      change ∑ p : Path nX nA k × StepOutcome nX nA, pathProb M p.1 * stepProb M (phiAt M p.1) p.2 = 1
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, stepProb_sum M, mul_one]
      exact pathProb_sum M k

lemma expAt_step (M : TabularInstance nX nA) (k : ℕ)
    (f : Path nX nA (k + 1) → ℝ) :
    expAt M (k + 1) f = expAt M k (fun h => condExp M (phiAt M h) (fun ω => f (h, ω))) := by
  unfold expAt condExp
  change ∑ p : Path nX nA k × StepOutcome nX nA,
      pathProb M p.1 * stepProb M (phiAt M p.1) p.2 * f p = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => by ring)

lemma prefixPath_self {k : ℕ} (p : Path nX nA k) :
    prefixPath le_rfl p = p := by
  cases k with
  | zero => simp [prefixPath]
  | succ k => simp [prefixPath]

lemma prefixPath_step {j k : ℕ} (hj : j ≤ k) (h : Path nX nA k) (ω : StepOutcome nX nA) :
    prefixPath (Nat.le_succ_of_le hj) (h, ω) = prefixPath hj h := by
  have hne : j ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hj)
  simp [prefixPath, hne]

lemma prefixPath_trans {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (p : Path nX nA k) :
    prefixPath hij (prefixPath hjk p) = prefixPath (le_trans hij hjk) p := by
  induction k with
  | zero =>
      have hj : j = 0 := Nat.le_zero.mp hjk
      subst hj
      have hi : i = 0 := Nat.le_zero.mp hij
      subst hi
      simp [prefixPath]
  | succ k ih =>
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · rw [prefixPath_self]
      · have hjk' : j ≤ k := Nat.lt_succ_iff.mp hlt
        have hik' : i ≤ k := le_trans hij hjk'
        rcases p with ⟨h, ω⟩
        rw [prefixPath_step hjk', prefixPath_step hik']
        exact ih hjk' h

lemma expAt_prefix (M : TabularInstance nX nA) {j k : ℕ} (hjk : j ≤ k)
    (f : Path nX nA j → ℝ) :
    expAt M k (fun p => f (prefixPath hjk p)) = expAt M j f := by
  induction k with
  | zero =>
      have hj : j = 0 := Nat.le_zero.mp hjk
      subst hj
      simp [expAt, prefixPath_self]
  | succ k ih =>
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · simp [prefixPath_self]
      · have hjk' : j ≤ k := Nat.lt_succ_iff.mp hlt
        rw [expAt_step]
        have hstep : (fun h : Path nX nA k =>
            condExp M (phiAt M h) (fun ω => f (prefixPath hjk (h, ω)))) =
            fun h : Path nX nA k => f (prefixPath hjk' h) := by
          funext h
          simp_rw [prefixPath_step hjk']
          exact condExp_const M (phiAt M h) _
        rw [hstep]
        exact ih hjk'

lemma expAt_const (M : TabularInstance nX nA) (k : ℕ) (a : ℝ) :
    expAt M k (fun _ => a) = a := by
  unfold expAt
  rw [← Finset.sum_mul, pathProb_sum M k, one_mul]

lemma expAt_add (M : TabularInstance nX nA) (k : ℕ) (f g : Path nX nA k → ℝ) :
    expAt M k (fun p => f p + g p) = expAt M k f + expAt M k g := by
  unfold expAt
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma expAt_sub (M : TabularInstance nX nA) (k : ℕ) (f g : Path nX nA k → ℝ) :
    expAt M k (fun p => f p - g p) = expAt M k f - expAt M k g := by
  unfold expAt
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma expAt_const_mul (M : TabularInstance nX nA) (k : ℕ) (a : ℝ) (f : Path nX nA k → ℝ) :
    expAt M k (fun p => a * f p) = a * expAt M k f := by
  unfold expAt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => by ring)

lemma expAt_sum {ι : Type*} (M : TabularInstance nX nA) (k : ℕ)
    (s : Finset ι) (f : ι → Path nX nA k → ℝ) :
    expAt M k (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, expAt M k (f i) := by
  unfold expAt
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma expAt_mono (M : TabularInstance nX nA) (k : ℕ)
    {f g : Path nX nA k → ℝ} (h : ∀ p, 0 < pathProb M p → f p ≤ g p) :
    expAt M k f ≤ expAt M k g := by
  unfold expAt
  refine Finset.sum_le_sum (fun p _ => ?_)
  rcases eq_or_lt_of_le (pathProb_nonneg M p) with h0 | hpos
  · rw [← h0]; simp
  · exact mul_le_mul_of_nonneg_left (h p hpos) hpos.le

lemma expAt_nonneg (M : TabularInstance nX nA) (k : ℕ)
    {f : Path nX nA k → ℝ} (h : ∀ p, 0 < pathProb M p → 0 ≤ f p) :
    0 ≤ expAt M k f := by
  have := expAt_mono M k (f := fun _ => 0) (g := f) h
  simpa [expAt_const] using this

lemma probAt_nonneg (M : TabularInstance nX nA) (k : ℕ) (E : Path nX nA k → Prop) :
    0 ≤ probAt M k E := by
  refine expAt_nonneg M k (fun p _ => ?_)
  classical
  split_ifs <;> norm_num

lemma probAt_le_one (M : TabularInstance nX nA) (k : ℕ) (E : Path nX nA k → Prop) :
    probAt M k E ≤ 1 := by
  rw [← expAt_const M k 1]
  refine expAt_mono M k (fun p _ => ?_)
  classical
  split_ifs <;> norm_num

lemma probAt_mono (M : TabularInstance nX nA) (k : ℕ) {E₁ E₂ : Path nX nA k → Prop}
    (h : ∀ p, 0 < pathProb M p → E₁ p → E₂ p) :
    probAt M k E₁ ≤ probAt M k E₂ := by
  refine expAt_mono M k (fun p hp => ?_)
  classical
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h p hp h1) h2
  · norm_num
  · exact le_rfl

lemma probAt_union_le (M : TabularInstance nX nA) (k : ℕ) (E₁ E₂ : Path nX nA k → Prop) :
    probAt M k (fun p => E₁ p ∨ E₂ p) ≤ probAt M k E₁ + probAt M k E₂ := by
  unfold probAt
  rw [← expAt_add]
  refine expAt_mono M k (fun p _ => ?_)
  classical
  by_cases h1 : E₁ p <;> by_cases h2 : E₂ p <;> simp [h1, h2]

lemma probAt_compl (M : TabularInstance nX nA) (k : ℕ) (E : Path nX nA k → Prop) :
    probAt M k (fun p => ¬ E p) = 1 - probAt M k E := by
  have hsum : probAt M k (fun p => ¬ E p) + probAt M k E = 1 := by
    rw [← expAt_const M k 1]
    unfold probAt
    rw [← expAt_add]
    unfold expAt
    refine Finset.sum_congr rfl (fun p _ => ?_)
    classical
    by_cases hE : E p <;> simp [hE]
  linarith

lemma markov_ge (M : TabularInstance nX nA) (k : ℕ) {f : Path nX nA k → ℝ}
    (hf : ∀ p, 0 < pathProb M p → 0 ≤ f p) {a : ℝ} (ha : 0 < a) :
    probAt M k (fun p => a ≤ f p) ≤ expAt M k f / a := by
  rw [le_div_iff₀ ha, mul_comm]
  unfold probAt
  rw [← expAt_const_mul]
  refine expAt_mono M k (fun p hp => ?_)
  classical
  split_ifs with hle
  · linarith
  · linarith [hf p hp]

lemma markov_gt (M : TabularInstance nX nA) (k : ℕ) {f : Path nX nA k → ℝ}
    (hf : ∀ p, 0 < pathProb M p → 0 ≤ f p) {a : ℝ} (ha : 0 < a) :
    probAt M k (fun p => a < f p) ≤ expAt M k f / a :=
  le_trans (probAt_mono M k (fun _ _ h => le_of_lt h)) (markov_ge M k hf ha)

lemma zeroErr_eq_sum_rowZeroErr (M : TabularInstance nX nA) (k : ℕ) :
    zeroErr M k = ∑ r : Row nX nA, rowZeroErr M r k :=
  expAt_sum M k Finset.univ _

lemma stepProb_pos_Q_pos (M : TabularInstance nX nA) (φ : Logits nX nA)
    (ω : StepOutcome nX nA) (hω : 0 < stepProb M φ ω) (r : Row nX nA) :
    0 < Q M r (ω r).1 := by
  by_contra hle
  have hQ0 : Q M r (ω r).1 = 0 := le_antisymm (not_lt.mp hle) (Q_nonneg M r (ω r).1)
  have h0 : rowOutcomeProb M φ r (ω r) = 0 := by simp [rowOutcomeProb, hQ0]
  have hprod : stepProb M φ ω = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ r) h0
  linarith

lemma pathProb_prefix_pos (M : TabularInstance nX nA) :
    ∀ {j k : ℕ} (hjk : j ≤ k) (p : Path nX nA k),
      0 < pathProb M p → 0 < pathProb M (prefixPath hjk p) := by
  intro j k
  induction k with
  | zero =>
      intro hjk p hp
      have hj : j = 0 := Nat.le_zero.mp hjk
      subst hj
      simpa [prefixPath_self] using hp
  | succ k ih =>
      intro hjk p hp
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · simpa [prefixPath_self] using hp
      · have hjk' : j ≤ k := Nat.lt_succ_iff.mp hlt
        rcases p with ⟨h, ω⟩
        rw [prefixPath_step hjk']
        have hh : 0 < pathProb M h := by
          by_contra hle
          have h0 : pathProb M h = 0 := le_antisymm (not_lt.mp hle) (pathProb_nonneg M h)
          simp [pathProb, h0] at hp
        exact ih hjk' h hh

lemma condExp_row_X_indicator (M : TabularInstance nX nA) (φ : Logits nX nA)
    (r : Row nX nA) (y : Fin nX) :
    condExp M φ (fun ω => indicator (ω r).1.1 y) = M.P r y := by
  rw [condExp_row_marginal M φ r (fun o => indicator o.1.1 y)]
  unfold rowOutcomeProb Q
  rw [Fintype.sum_prod_type]
  have h1 : ∀ r' : Row nX nA,
      ∑ z : Fin nX, M.P r r'.1 * M.π r'.1 r'.2 * softmax (φ r') z * indicator r'.1 y =
        M.P r r'.1 * M.π r'.1 r'.2 * indicator r'.1 y := by
    intro r'
    have hrw : ∀ z : Fin nX,
        M.P r r'.1 * M.π r'.1 r'.2 * softmax (φ r') z * indicator r'.1 y =
          (M.P r r'.1 * M.π r'.1 r'.2 * indicator r'.1 y) * softmax (φ r') z :=
      fun z => by ring
    simp_rw [hrw, ← Finset.mul_sum, softmax_sum M.hnX, mul_one]
  simp_rw [h1]
  rw [Fintype.sum_prod_type]
  have h2 : ∀ x' : Fin nX,
      ∑ a' : Fin nA, M.P r x' * M.π x' a' * indicator x' y = M.P r x' * indicator x' y := by
    intro x'
    have hrw : ∀ a' : Fin nA,
        M.P r x' * M.π x' a' * indicator x' y = (M.P r x' * indicator x' y) * M.π x' a' :=
      fun a' => by ring
    simp_rw [hrw, ← Finset.mul_sum, M.hπ_sum, mul_one]
  simp_rw [h2]
  simp [indicator]

lemma condExp_row_Y_indicator (M : TabularInstance nX nA) (φ : Logits nX nA)
    (r : Row nX nA) (y : Fin nX) :
    condExp M φ (fun ω => indicator (ω r).2 y) =
      ∑ r' : Row nX nA, Q M r r' * softmax (φ r') y := by
  rw [condExp_row_marginal M φ r (fun o => indicator o.2 y)]
  unfold rowOutcomeProb
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun r' _ => ?_)
  simp [indicator]

lemma condExp_row_backup (M : TabularInstance nX nA) (φ : Logits nX nA)
    (r : Row nX nA) (y : Fin nX) :
    condExp M φ (fun ω => (1 - M.γ) * indicator (ω r).1.1 y + M.γ * indicator (ω r).2 y) =
      bellmanOp M (softmaxRowwise φ) r y := by
  rw [condExp_add, condExp_const_mul, condExp_const_mul,
    condExp_row_X_indicator, condExp_row_Y_indicator]
  rfl

lemma condExp_stepUpdate_sub (M : TabularInstance nX nA) (j : ℕ) (φ : Logits nX nA)
    (r : Row nX nA) (y : Fin nX) :
    condExp M φ (fun ω => stepUpdate M j φ ω r y - φ r y) =
      stepSize M j * (bellmanOp M (softmaxRowwise φ) r y - softmax (φ r) y) := by
  have hsub : (fun ω => stepUpdate M j φ ω r y - φ r y) =
      fun ω => stepSize M j *
        (((1 - M.γ) * indicator (ω r).1.1 y + M.γ * indicator (ω r).2 y) - softmax (φ r) y) := by
    funext ω; unfold stepUpdate; ring
  rw [hsub, condExp_const_mul, condExp_sub, condExp_row_backup, condExp_const]

lemma prob_diff_sq_sum_le_two {m : ℕ} {u v : Fin m → ℝ}
    (hu0 : ∀ y, 0 ≤ u y) (hu1 : ∑ y, u y = 1)
    (hv0 : ∀ y, 0 ≤ v y) (hv1 : ∑ y, v y = 1) :
    rowL2Sq u v ≤ 2 := by
  unfold rowL2Sq
  have hu_le : ∀ y, u y ≤ 1 := fun y => by
    rw [← hu1]; exact Finset.single_le_sum (fun z _ => hu0 z) (Finset.mem_univ y)
  have hv_le : ∀ y, v y ≤ 1 := fun y => by
    rw [← hv1]; exact Finset.single_le_sum (fun z _ => hv0 z) (Finset.mem_univ y)
  have hstep : ∀ y, (u y - v y) ^ 2 ≤ u y + v y := fun y => by
    have h1 := hu0 y; have h2 := hv0 y; have h3 := hu_le y; have h4 := hv_le y
    nlinarith
  calc ∑ y : Fin m, (u y - v y) ^ 2
      ≤ ∑ y : Fin m, (u y + v y) := Finset.sum_le_sum (fun y _ => hstep y)
    _ = (∑ y : Fin m, u y) + (∑ y : Fin m, v y) := Finset.sum_add_distrib
    _ = 2 := by rw [hu1, hv1]; norm_num

lemma backup_vec_nonneg (M : TabularInstance nX nA) (o : RowOutcome nX nA) (y : Fin nX) :
    0 ≤ (1 - M.γ) * indicator o.1.1 y + M.γ * indicator o.2 y := by
  have h1 : 0 ≤ indicator o.1.1 y := by unfold indicator; split_ifs <;> norm_num
  have h2 : 0 ≤ indicator o.2 y := by unfold indicator; split_ifs <;> norm_num
  have h3 : 0 ≤ 1 - M.γ := by linarith [M.hγ_lt]
  have h4 : 0 ≤ M.γ := M.hγ_pos.le
  positivity

lemma backup_vec_sum (M : TabularInstance nX nA) (o : RowOutcome nX nA) :
    ∑ y : Fin nX, ((1 - M.γ) * indicator o.1.1 y + M.γ * indicator o.2 y) = 1 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp [indicator]

lemma deltaPhi_norm_sq_le (M : TabularInstance nX nA) (j : ℕ) (φ : Logits nX nA)
    (ω : StepOutcome nX nA) (r : Row nX nA) :
    ∑ y : Fin nX, (stepUpdate M j φ ω r y - φ r y) ^ 2 ≤ 2 * (stepSize M j) ^ 2 := by
  have hrewrite : ∀ y : Fin nX,
      (stepUpdate M j φ ω r y - φ r y) ^ 2 =
        (stepSize M j) ^ 2 *
          (((1 - M.γ) * indicator (ω r).1.1 y + M.γ * indicator (ω r).2 y) -
            softmax (φ r) y) ^ 2 := by
    intro y; unfold stepUpdate; ring
  simp_rw [hrewrite, ← Finset.mul_sum]
  have h2 : rowL2Sq (fun y => (1 - M.γ) * indicator (ω r).1.1 y + M.γ * indicator (ω r).2 y)
      (softmax (φ r)) ≤ 2 :=
    prob_diff_sq_sum_le_two (backup_vec_nonneg M (ω r)) (backup_vec_sum M (ω r))
      (softmax_nonneg M.hnX (φ r)) (softmax_sum M.hnX (φ r))
  unfold rowL2Sq at h2
  nlinarith [sq_nonneg (stepSize M j)]

-- ============================================================================
-- Section 2: Elementary Analytic Inequalities & Step-Size Bounds
-- ============================================================================

lemma cauchy_schwarz_finset {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s a b

lemma weighted_cauchy_schwarz_finset {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * a i) ^ 2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * (a i) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * a i)
  have hL : ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * a i) = ∑ i ∈ s, w i * a i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have hR1 : ∑ i ∈ s, (Real.sqrt (w i)) ^ 2 = ∑ i ∈ s, w i :=
    Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hw i hi))
  have hR2 : ∑ i ∈ s, (Real.sqrt (w i) * a i) ^ 2 = ∑ i ∈ s, w i * (a i) ^ 2 := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [hL, hR1, hR2] at h
  exact h

lemma sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) a
  simpa using h

lemma jensen_cube_sq {ι : Type*} (s : Finset ι) (p X : ι → ℝ)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) (hX : ∀ i ∈ s, 0 ≤ X i) :
    (∑ i ∈ s, p i * (X i) ^ 2) * Real.sqrt (∑ i ∈ s, p i * (X i) ^ 2) ≤
      ∑ i ∈ s, p i * (X i) ^ 3 := by
  set y1 := ∑ i ∈ s, p i * X i
  set y2 := ∑ i ∈ s, p i * (X i) ^ 2
  set y3 := ∑ i ∈ s, p i * (X i) ^ 3
  have hy1_nonneg : 0 ≤ y1 := Finset.sum_nonneg (fun i hi => mul_nonneg (hp0 i hi) (hX i hi))
  have hy2_nonneg : 0 ≤ y2 := Finset.sum_nonneg (fun i hi => mul_nonneg (hp0 i hi) (sq_nonneg _))
  have hy3_nonneg : 0 ≤ y3 := Finset.sum_nonneg (fun i hi => mul_nonneg (hp0 i hi) (pow_nonneg (hX i hi) 3))
  have hcs1 : y1 ^ 2 ≤ y2 := by
    have h := weighted_cauchy_schwarz_finset s p X hp0
    simpa [hp1, y1, y2] using h
  have hcs2 : y2 ^ 2 ≤ y1 * y3 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i => Real.sqrt (p i * X i)) (fun i => Real.sqrt (p i * X i) * X i)
    have hL : ∑ i ∈ s, Real.sqrt (p i * X i) * (Real.sqrt (p i * X i) * X i) = y2 := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [← mul_assoc, Real.mul_self_sqrt (mul_nonneg (hp0 i hi) (hX i hi))]
      ring
    have hR1 : ∑ i ∈ s, (Real.sqrt (p i * X i)) ^ 2 = y1 :=
      Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (mul_nonneg (hp0 i hi) (hX i hi)))
    have hR2 : ∑ i ∈ s, (Real.sqrt (p i * X i) * X i) ^ 2 = y3 := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hp0 i hi) (hX i hi))]
      ring
    rw [hL, hR1, hR2] at h
    exact h
  have hsqrt : y1 ≤ Real.sqrt y2 := by
    rw [← Real.sqrt_sq hy1_nonneg]
    exact Real.sqrt_le_sqrt hcs1
  rcases eq_or_lt_of_le hy2_nonneg with hy2_zero | hy2_pos
  · rw [← hy2_zero]; simp [hy3_nonneg]
  · have hsqrt_pos : 0 < Real.sqrt y2 := Real.sqrt_pos.mpr hy2_pos
    have hmul : y2 ^ 2 ≤ Real.sqrt y2 * y3 := le_trans hcs2 (mul_le_mul_of_nonneg_right hsqrt hy3_nonneg)
    have hcube : (y2 * Real.sqrt y2) * Real.sqrt y2 = y2 ^ 2 := by
      rw [mul_assoc, Real.mul_self_sqrt hy2_nonneg]; ring
    nlinarith

-- Master 1D Taylor bounds for g(t) = log (∑ i ∈ s, p i * exp (t * x i))
lemma logSumExp_derivs {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) :
    let Z : ℝ → ℝ := fun t => ∑ i ∈ s, p i * Real.exp (t * x i)
    let g : ℝ → ℝ := fun t => Real.log (Z t)
    let g' : ℝ → ℝ := fun t => (∑ i ∈ s, p i * Real.exp (t * x i) * x i) / Z t
    let g'' : ℝ → ℝ := fun t =>
      (∑ i ∈ s, (p i * Real.exp (t * x i) / Z t) * (x i) ^ 2) - (g' t) ^ 2
    (∀ t, 0 < Z t) ∧
    (∀ t, HasDerivAt g (g' t) t) ∧
    (∀ t, HasDerivAt g' (g'' t) t) ∧
    (∀ t, 0 ≤ g'' t) := by
  intro Z g g' g''
  have hZ_pos : ∀ t, 0 < Z t := by
    intro t
    have hex : ∃ i ∈ s, 0 < p i := by
      by_contra h
      push_neg at h
      have h0 : ∑ i ∈ s, p i = 0 :=
        Finset.sum_eq_zero (fun i hi => le_antisymm (h i hi) (hp0 i hi))
      linarith
    rcases hex with ⟨i₀, hi₀, hpi₀⟩
    have hterm : 0 < p i₀ * Real.exp (t * x i₀) := mul_pos hpi₀ (Real.exp_pos _)
    have hle : p i₀ * Real.exp (t * x i₀) ≤ Z t :=
      Finset.single_le_sum (f := fun i => p i * Real.exp (t * x i))
        (fun i hi => mul_nonneg (hp0 i hi) (Real.exp_pos _).le) hi₀
    linarith
  have hZ_deriv : ∀ t, HasDerivAt Z (∑ i ∈ s, p i * Real.exp (t * x i) * x i) t := by
    intro t
    have hterm : ∀ i ∈ s, HasDerivAt (fun u => p i * Real.exp (u * x i))
        (p i * Real.exp (t * x i) * x i) t := by
      intro i _
      have h1 : HasDerivAt (fun u => u * x i) (x i) t := by
        simpa using (hasDerivAt_id t).mul_const (x i)
      have h2 := (Real.hasDerivAt_exp (t * x i)).comp t h1
      have h3 := h2.const_mul (p i)
      convert h3 using 1
      ring
    simpa [Z] using HasDerivAt.fun_sum hterm
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    exact (hZ_deriv t).log (hZ_pos t).ne'
  have hg'_deriv : ∀ t, HasDerivAt g' (g'' t) t := by
    intro t
    set N : ℝ → ℝ := fun u => ∑ i ∈ s, p i * Real.exp (u * x i) * x i
    have hN_deriv : HasDerivAt N (∑ i ∈ s, p i * Real.exp (t * x i) * (x i) ^ 2) t := by
      have hterm : ∀ i ∈ s, HasDerivAt (fun u => p i * Real.exp (u * x i) * x i)
          (p i * Real.exp (t * x i) * (x i) ^ 2) t := by
        intro i _
        have h1 : HasDerivAt (fun u => u * x i) (x i) t := by
          simpa using (hasDerivAt_id t).mul_const (x i)
        have h2 := ((Real.hasDerivAt_exp (t * x i)).comp t h1).const_mul (p i)
        have h3 := h2.mul_const (x i)
        convert h3 using 1
        ring
      simpa [N] using HasDerivAt.fun_sum hterm
    have hq := hN_deriv.div (hZ_deriv t) (hZ_pos t).ne'
    convert hq using 1
    have hZne : Z t ≠ 0 := (hZ_pos t).ne'
    have hsum_div : ∑ i ∈ s, p i * Real.exp (t * x i) / Z t * (x i) ^ 2 =
        (∑ i ∈ s, p i * Real.exp (t * x i) * (x i) ^ 2) / Z t := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    change (∑ i ∈ s, p i * Real.exp (t * x i) / Z t * (x i) ^ 2) - (N t / Z t) ^ 2 =
      ((∑ i ∈ s, p i * Real.exp (t * x i) * (x i) ^ 2) * Z t - N t * N t) / (Z t) ^ 2
    rw [hsum_div]
    field_simp [hZne]
  have hg''_nonneg : ∀ t, 0 ≤ g'' t := by
    intro t
    let q : ι → ℝ := fun i => p i * Real.exp (t * x i) / Z t
    have hq0 : ∀ i ∈ s, 0 ≤ q i := fun i hi =>
      div_nonneg (mul_nonneg (hp0 i hi) (Real.exp_pos _).le) (hZ_pos t).le
    have hq1 : ∑ i ∈ s, q i = 1 := by
      simp_rw [q, div_eq_mul_inv]
      rw [← Finset.sum_mul, mul_inv_cancel₀ (hZ_pos t).ne']
    have hmean : ∑ i ∈ s, q i * x i = g' t := by
      simp_rw [q, div_eq_mul_inv]
      change ∑ i ∈ s, p i * Real.exp (t * x i) * (Z t)⁻¹ * x i =
        (∑ i ∈ s, p i * Real.exp (t * x i) * x i) / Z t
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    have hcs := weighted_cauchy_schwarz_finset s q x hq0
    rw [hq1, one_mul, hmean] at hcs
    change 0 ≤ (∑ i ∈ s, q i * (x i) ^ 2) - (g' t) ^ 2
    linarith
  exact ⟨hZ_pos, hg_deriv, hg'_deriv, hg''_nonneg⟩

lemma logSumExp_taylor_bounds {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1)
    {T B : ℝ} (hT : 0 ≤ T)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∑ i ∈ s, (p i * Real.exp (t * x i) / ∑ j ∈ s, p j * Real.exp (t * x j)) * (x i) ^ 2) ≤ B) :
    (∑ i ∈ s, p i * x i) * T ≤ Real.log (∑ i ∈ s, p i * Real.exp (T * x i)) ∧
    Real.log (∑ i ∈ s, p i * Real.exp (T * x i)) ≤
      (∑ i ∈ s, p i * x i) * T + (B / 2) * T ^ 2 := by
  obtain ⟨hZ_pos, hg_deriv, hg'_deriv, hg''_nonneg⟩ := logSumExp_derivs s p x hp0 hp1
  set Z : ℝ → ℝ := fun t => ∑ i ∈ s, p i * Real.exp (t * x i)
  set g : ℝ → ℝ := fun t => Real.log (Z t)
  set g' : ℝ → ℝ := fun t => (∑ i ∈ s, p i * Real.exp (t * x i) * x i) / Z t
  set g'' : ℝ → ℝ := fun t =>
    (∑ i ∈ s, (p i * Real.exp (t * x i) / Z t) * (x i) ^ 2) - (g' t) ^ 2
  have hZ0 : Z 0 = 1 := by simp [Z, hp1]
  have hg0 : g 0 = 0 := by simp [g, hZ0]
  have hg'0 : g' 0 = ∑ i ∈ s, p i * x i := by simp [g', hZ0]
  constructor
  · -- Lower bound: k(t) = g(t) - g'(0) * t has k(0) = 0, k'(t) = g'(t) - g'(0) ≥ 0 on [0, T]
    have hg'_mono : Monotone g' :=
      monotone_of_deriv_nonneg (fun t => (hg'_deriv t).differentiableAt)
        (fun t => by rw [(hg'_deriv t).deriv]; exact hg''_nonneg t)
    set k : ℝ → ℝ := fun t => g t - g' 0 * t
    have hk_deriv : ∀ t, HasDerivAt k (g' t - g' 0) t := fun t => by
      have hlin : HasDerivAt (fun u => g' 0 * u) (g' 0) t := by
        simpa using (hasDerivAt_id t).const_mul (g' 0)
      exact (hg_deriv t).sub hlin
    have hk_mono : MonotoneOn k (Set.Icc 0 T) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
        (fun t _ => (hk_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hk_deriv t).hasDerivWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          have := hg'_mono ht.1.le
          linarith)
    have h0T := hk_mono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    simp only [k, hg0, hg'0, mul_zero, sub_zero] at h0T
    linarith
  · -- Upper bound: h(t) = g(t) - g'(0) * t - (B/2) * t^2 has h''(t) ≤ 0 on [0, T]
    set h' : ℝ → ℝ := fun t => g' t - g' 0 - B * t
    have hh'_deriv : ∀ t, HasDerivAt h' (g'' t - B) t := fun t => by
      have h1 : HasDerivAt (fun u => g' u - g' 0) (g'' t) t := (hg'_deriv t).sub_const (g' 0)
      have h2 : HasDerivAt (fun u => B * u) B t := by simpa using (hasDerivAt_id t).const_mul B
      exact h1.sub h2
    have hh'_anti : AntitoneOn h' (Set.Icc 0 T) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        (fun t _ => (hh'_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hh'_deriv t).hasDerivWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          have hBt := hB t ⟨ht.1.le, ht.2.le⟩
          have hsq : 0 ≤ (g' t) ^ 2 := sq_nonneg _
          dsimp only [g'']
          linarith)
    set h : ℝ → ℝ := fun t => g t - g' 0 * t - (B / 2) * t ^ 2
    have hh_deriv : ∀ t, HasDerivAt h (h' t) t := fun t => by
      have h1 : HasDerivAt (fun u => g u - g' 0 * u) (g' t - g' 0) t := by
        have hl : HasDerivAt (fun u => g' 0 * u) (g' 0) t := by
          simpa using (hasDerivAt_id t).const_mul (g' 0)
        exact (hg_deriv t).sub hl
      have h2 : HasDerivAt (fun u => (B / 2) * u ^ 2) (B * t) t := by
        have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        convert hsq.const_mul (B / 2) using 1
        ring
      exact h1.sub h2
    have hh_anti : AntitoneOn h (Set.Icc 0 T) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hh_deriv t).hasDerivWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          have := hh'_anti ⟨le_rfl, hT⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
          simp only [h', mul_zero, sub_self] at this
          exact this)
    have h0T := hh_anti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    simp only [h, hg0, hg'0, mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at h0T
    linarith

lemma logSumExp_convex {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) :
    ∑ i ∈ s, p i * x i ≤ Real.log (∑ i ∈ s, p i * Real.exp (x i)) := by
  have h := (logSumExp_taylor_bounds s p x hp0 hp1 (T := 1) (B := ∑ i ∈ s, (x i) ^ 2)
    (by norm_num) (fun t _ => by
      have hZ : 0 < ∑ j ∈ s, p j * Real.exp (t * x j) :=
        (logSumExp_derivs s p x hp0 hp1).1 t
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hq_le : p i * Real.exp (t * x i) / ∑ j ∈ s, p j * Real.exp (t * x j) ≤ 1 := by
        rw [div_le_one hZ]
        exact Finset.single_le_sum (f := fun j => p j * Real.exp (t * x j))
          (fun j hj => mul_nonneg (hp0 j hj) (Real.exp_pos _).le) hi
      nlinarith [sq_nonneg (x i)])).1
  simpa using h

lemma logSumExp_smooth {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) :
    Real.log (∑ i ∈ s, p i * Real.exp (x i)) ≤
      (∑ i ∈ s, p i * x i) + (1 / 2) * ∑ i ∈ s, (x i) ^ 2 := by
  have h := (logSumExp_taylor_bounds s p x hp0 hp1 (T := 1) (B := ∑ i ∈ s, (x i) ^ 2)
    (by norm_num) (fun t _ => by
      have hZ : 0 < ∑ j ∈ s, p j * Real.exp (t * x j) :=
        (logSumExp_derivs s p x hp0 hp1).1 t
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hq_le : p i * Real.exp (t * x i) / ∑ j ∈ s, p j * Real.exp (t * x j) ≤ 1 := by
        rw [div_le_one hZ]
        exact Finset.single_le_sum (f := fun j => p j * Real.exp (t * x j))
          (fun j hj => mul_nonneg (hp0 j hj) (Real.exp_pos _).le) hi
      nlinarith [sq_nonneg (x i)])).2
  simpa [div_eq_mul_inv, mul_comm] using h

lemma hoeffding_finset {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1)
    (hmean : ∑ i ∈ s, p i * x i = 0)
    {M : ℝ} (hM : 0 ≤ M) (hbnd : ∀ i ∈ s, 0 < p i → |x i| ≤ M)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∑ i ∈ s, p i * Real.exp (θ * x i) ≤ Real.exp (θ ^ 2 * M ^ 2 / 2) := by
  have hZpos : 0 < ∑ i ∈ s, p i * Real.exp (θ * x i) :=
    (logSumExp_derivs s p x hp0 hp1).1 θ
  have hB : ∀ t ∈ Set.Icc (0 : ℝ) θ,
      (∑ i ∈ s, (p i * Real.exp (t * x i) / ∑ j ∈ s, p j * Real.exp (t * x j)) * (x i) ^ 2) ≤
        M ^ 2 := by
    intro t _
    have hZt : 0 < ∑ j ∈ s, p j * Real.exp (t * x j) :=
      (logSumExp_derivs s p x hp0 hp1).1 t
    calc ∑ i ∈ s, (p i * Real.exp (t * x i) / ∑ j ∈ s, p j * Real.exp (t * x j)) * (x i) ^ 2
        ≤ ∑ i ∈ s, (p i * Real.exp (t * x i) / ∑ j ∈ s, p j * Real.exp (t * x j)) * M ^ 2 := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          rcases eq_or_lt_of_le (hp0 i hi) with hpz | hpp
          · rw [← hpz]; simp
          · have hq0 : 0 ≤ p i * Real.exp (t * x i) / ∑ j ∈ s, p j * Real.exp (t * x j) :=
              div_nonneg (mul_nonneg hpp.le (Real.exp_pos _).le) hZt.le
            have hsq : (x i) ^ 2 ≤ M ^ 2 := by
              have habs := hbnd i hi hpp
              rw [← sq_abs (x i)]
              exact sq_le_sq' (by linarith [abs_nonneg (x i)]) habs
            exact mul_le_mul_of_nonneg_left hsq hq0
      _ = (∑ i ∈ s, p i * Real.exp (t * x i) / ∑ j ∈ s, p j * Real.exp (t * x j)) * M ^ 2 :=
          (Finset.sum_mul _ _ _).symm
      _ = M ^ 2 := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, mul_inv_cancel₀ hZt.ne', one_mul]
  have hlog := (logSumExp_taylor_bounds s p x hp0 hp1 hθ hB).2
  rw [hmean, zero_mul, zero_add] at hlog
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hZpos] at hexp
  convert hexp using 2
  ring

-- Elementary exp / log inequalities

lemma exp_sub_one_le_of_le {u v C : ℝ} (huv : u ≤ v) (hv0 : 0 ≤ v) (hvC : v ≤ C) :
    Real.exp u - 1 ≤ Real.exp C * v := by
  have h1 : Real.exp u - 1 ≤ Real.exp v - 1 := sub_le_sub_right (Real.exp_le_exp.mpr huv) 1
  set h : ℝ → ℝ := fun t => Real.exp t - 1 - Real.exp C * t
  have hh_deriv : ∀ t, HasDerivAt h (Real.exp t - Real.exp C) t := fun t => by
    have hlin : HasDerivAt (fun x => Real.exp C * x) (Real.exp C) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.exp C)
    exact ((Real.hasDerivAt_exp t).sub_const 1).sub hlin
  have hh_anti : AntitoneOn h (Set.Icc 0 C) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 C)
      (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hh_deriv t).hasDerivWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        linarith [Real.exp_le_exp.mpr ht.2.le])
  have h0v := hh_anti ⟨le_rfl, le_trans hv0 hvC⟩ ⟨hv0, hvC⟩ hv0
  simp only [h, Real.exp_zero, sub_self, mul_zero] at h0v
  linarith

lemma exp_sub_one_quad {u C : ℝ} (hC : 0 ≤ C) (hu : |u| ≤ C) :
    Real.exp u - 1 ≤ u + (Real.exp C / 2) * u ^ 2 := by
  set h' : ℝ → ℝ := fun t => Real.exp t - 1 - Real.exp C * t
  have hh'_deriv : ∀ t, HasDerivAt h' (Real.exp t - Real.exp C) t := fun t => by
    have hlin : HasDerivAt (fun x => Real.exp C * x) (Real.exp C) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.exp C)
    exact ((Real.hasDerivAt_exp t).sub_const 1).sub hlin
  have hh'_anti : AntitoneOn h' (Set.Icc (-C) C) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (-C) C)
      (fun t _ => (hh'_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hh'_deriv t).hasDerivWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        linarith [Real.exp_le_exp.mpr ht.2.le])
  set h : ℝ → ℝ := fun t => Real.exp t - 1 - t - (Real.exp C / 2) * t ^ 2
  have hh_deriv : ∀ t, HasDerivAt h (h' t) t := fun t => by
    have h1 : HasDerivAt (fun x => Real.exp x - 1 - x) (Real.exp t - 1) t :=
      ((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun x => (Real.exp C / 2) * x ^ 2) (Real.exp C * t) t := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert hsq.const_mul (Real.exp C / 2) using 1
      ring
    exact h1.sub h2
  have huIcc : u ∈ Set.Icc (-C) C := abs_le.mp hu
  have h0Icc : (0 : ℝ) ∈ Set.Icc (-C) C := ⟨by linarith, hC⟩
  rcases le_or_gt 0 u with hu0 | hu0
  · have hh_anti : AntitoneOn h (Set.Icc 0 C) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 C)
        (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hh_deriv t).hasDerivWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          have := hh'_anti h0Icc ⟨by linarith [ht.1], ht.2.le⟩ ht.1.le
          simp only [h', Real.exp_zero, sub_self, mul_zero] at this
          exact this)
    have hle := hh_anti ⟨le_rfl, hC⟩ ⟨hu0, huIcc.2⟩ hu0
    simp only [h, Real.exp_zero, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hle
    linarith
  · have hh_mono : MonotoneOn h (Set.Icc (-C) 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-C) 0)
        (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hh_deriv t).hasDerivWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          have := hh'_anti ⟨ht.1.le, by linarith [ht.2]⟩ h0Icc ht.2.le
          simp only [h', Real.exp_zero, sub_self, mul_zero] at this
          exact this)
    have hle := hh_mono ⟨huIcc.1, hu0.le⟩ ⟨by linarith, le_rfl⟩ hu0.le
    simp only [h, Real.exp_zero, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hle
    linarith

lemma abs_exp_sub_one_le {u C : ℝ} (hu : |u| ≤ C) :
    |Real.exp u - 1| ≤ Real.exp C * |u| := by
  have hC : 0 ≤ C := le_trans (abs_nonneg u) hu
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hu ⊢
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu0))]
    exact exp_sub_one_le_of_le le_rfl hu0 hu
  · rw [abs_of_neg hu0] at hu ⊢
    have hle1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu0.le
    rw [abs_of_nonpos (sub_nonpos.mpr hle1)]
    have hmul : -(Real.exp u - 1) = Real.exp u * (Real.exp (-u) - 1) := by
      rw [mul_sub, ← Real.exp_add]; simp
    rw [hmul]
    have hpos : 0 ≤ Real.exp (-u) - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
    have h1 : Real.exp (-u) - 1 ≤ Real.exp C * (-u) :=
      exp_sub_one_le_of_le le_rfl (by linarith) hu
    calc Real.exp u * (Real.exp (-u) - 1)
        ≤ 1 * (Real.exp (-u) - 1) := mul_le_mul_of_nonneg_right hle1 hpos
      _ = Real.exp (-u) - 1 := one_mul _
      _ ≤ Real.exp C * (-u) := h1

lemma inv_sqrt_one_sub_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    1 + u / 2 ≤ 1 / Real.sqrt (1 - u) := by
  have h1u : 0 < 1 - u := by linarith
  have hsq_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr h1u
  rw [le_div_iff₀ hsq_pos]
  have hLHS0 : 0 ≤ (1 + u / 2) * Real.sqrt (1 - u) := by positivity
  have hsq : ((1 + u / 2) * Real.sqrt (1 - u)) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt h1u.le]
    nlinarith [sq_nonneg u]
  nlinarith [sq_nonneg ((1 + u / 2) * Real.sqrt (1 - u) - 1)]

lemma mul_log_div_add_sub_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u * Real.log (u / v) + v - u ≤ (u - v) ^ 2 / v := by
  have hlog : Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu hv)
  have hmul : u * Real.log (u / v) ≤ u * (u / v - 1) := mul_le_mul_of_nonneg_left hlog hu.le
  have halg : u * (u / v - 1) + v - u = (u - v) ^ 2 / v := by
    field_simp [hv.ne']; ring
  linarith

lemma abs_log_sub_log_le {m u v : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| / m := by
  have hup : 0 < u := lt_of_lt_of_le hm hu
  have hvp : 0 < v := lt_of_lt_of_le hm hv
  rcases le_total v u with hvu | huv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hvp hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu), ← Real.log_div hup.ne' hvp.ne']
    calc Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hup hvp)
      _ = (u - v) / v := by field_simp [hvp.ne']
      _ ≤ (u - v) / m := div_le_div_of_nonneg_left (sub_nonneg.mpr hvu) hm hv
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hup huv)),
      abs_of_nonpos (sub_nonpos.mpr huv)]
    have heq : -(Real.log u - Real.log v) = Real.log (v / u) := by
      rw [Real.log_div hvp.ne' hup.ne']; ring
    rw [heq]
    calc Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hvp hup)
      _ = (v - u) / u := by field_simp [hup.ne']
      _ ≤ (v - u) / m := div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hm hu
      _ = -(u - v) / m := by ring

-- Pinsker's inequality for finite discrete distributions
lemma log_sum_ineq_finset {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hqpos : ∀ i ∈ s, 0 < q i)
    (hP : 0 < ∑ i ∈ s, p i) :
    (∑ i ∈ s, p i) * Real.log ((∑ i ∈ s, p i) / (∑ i ∈ s, q i)) ≤
      ∑ i ∈ s, if 0 < p i then p i * Real.log (p i / q i) else 0 := by
  set P := ∑ i ∈ s, p i
  set Qs := ∑ i ∈ s, q i
  have hQpos : 0 < Qs := by
    have hex : ∃ i ∈ s, 0 < p i := by
      by_contra h; push_neg at h
      linarith [Finset.sum_eq_zero (fun i hi => le_antisymm (h i hi) (hp0 i hi))]
    rcases hex with ⟨i₀, hi₀, _⟩
    exact lt_of_lt_of_le (hqpos i₀ hi₀)
      (Finset.single_le_sum (fun j hj => (hqpos j hj).le) hi₀)
  have hterm : ∀ i ∈ s,
      (if 0 < p i then p i * Real.log (p i / q i) else 0) - p i * Real.log (P / Qs) ≥
        p i - (P / Qs) * q i := by
    intro i hi
    by_cases hpi : 0 < p i
    · simp only [hpi, ↓reduceIte]
      have hqi := hqpos i hi
      have hratio : 0 < (q i / Qs) / (p i / P) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hratio
      have hlog_eq : Real.log ((q i / Qs) / (p i / P)) =
          Real.log (P / Qs) - Real.log (p i / q i) := by
        rw [Real.log_div (div_pos hqi hQpos).ne' (div_pos hpi hP).ne',
          Real.log_div hqi.ne' hQpos.ne', Real.log_div hpi.ne' hP.ne',
          Real.log_div hP.ne' hQpos.ne', Real.log_div hpi.ne' hqi.ne']
        ring
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpi.le
      have halg : p i * ((q i / Qs) / (p i / P) - 1) = (P / Qs) * q i - p i := by
        field_simp [hpi.ne', hP.ne', hQpos.ne']
      linarith
    · have hpz : p i = 0 := le_antisymm (not_lt.mp hpi) (hp0 i hi)
      have hnonneg : 0 ≤ (P / Qs) * q i := mul_nonneg (div_nonneg hP.le hQpos.le) (hqpos i hi).le
      simp only [hpz, lt_irrefl, ↓reduceIte, zero_mul, sub_zero, zero_sub, ge_iff_le]
      linarith
  have hsum := Finset.sum_le_sum (fun i hi => hterm i hi)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
  have hcancel : P - P / Qs * Qs = 0 := by field_simp [hQpos.ne']; ring
  linarith

lemma binary_pinsker {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (h1 : b = 1 → a = 1) :
    2 * (a - b) ^ 2 ≤
      (if 0 < a then a * Real.log (a / b) else 0) +
      (if a < 1 then (1 - a) * Real.log ((1 - a) / (1 - b)) else 0) := by
  by_cases hb_eq : b = 1
  · have ha_eq : a = 1 := h1 hb_eq
    subst hb_eq; subst ha_eq; simp
  · have hb_lt : b < 1 := lt_of_le_of_ne hb1 hb_eq
    have h1b : 0 < 1 - b := by linarith
    -- Fix b ∈ (0, 1) and show f(a) ≥ 0 on [0, 1] via f(b) = 0, f'(b) = 0, f''(a) ≥ 0 on (0, 1)
    set f : ℝ → ℝ := fun x =>
      (if 0 < x then x * Real.log (x / b) else 0) +
      (if x < 1 then (1 - x) * Real.log ((1 - x) / (1 - b)) else 0) - 2 * (x - b) ^ 2
    set g : ℝ → ℝ := fun x =>
      x * Real.log (x / b) + (1 - x) * Real.log ((1 - x) / (1 - b)) - 2 * (x - b) ^ 2
    set g' : ℝ → ℝ := fun x =>
      Real.log (x / b) - Real.log ((1 - x) / (1 - b)) - 4 * (x - b)
    have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have h1x : 0 < 1 - x := by linarith [hx.2]
      have hA : HasDerivAt (fun t => t * Real.log (t / b)) (Real.log (x / b) + 1) x := by
        have h1' : HasDerivAt (fun t => t / b) (1 / b) x := by
          simpa using (hasDerivAt_id x).div_const b
        have h2' : HasDerivAt (fun t => Real.log (t / b)) (1 / x) x := by
          convert h1'.log (div_pos hx0 hb0).ne' using 1
          field_simp [hx0.ne', hb0.ne']
        convert (hasDerivAt_id x).mul h2' using 1
        simp only [id_eq]
        field_simp [hx0.ne']
      have hB : HasDerivAt (fun t => (1 - t) * Real.log ((1 - t) / (1 - b)))
          (-(Real.log ((1 - x) / (1 - b)) + 1)) x := by
        have h0' : HasDerivAt (fun t => 1 - t) (-1) x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        have h1' : HasDerivAt (fun t => (1 - t) / (1 - b)) ((-1) / (1 - b)) x :=
          h0'.div_const (1 - b)
        have h2' : HasDerivAt (fun t => Real.log ((1 - t) / (1 - b))) (-1 / (1 - x)) x := by
          convert h1'.log (div_pos h1x h1b).ne' using 1
          field_simp [h1x.ne', h1b.ne']
        convert h0'.mul h2' using 1
        field_simp [h1x.ne']
        ring
      have hC : HasDerivAt (fun t => 2 * (t - b) ^ 2) (4 * (x - b)) x := by
        have hsub : HasDerivAt (fun t => t - b) 1 x := (hasDerivAt_id x).sub_const b
        have hsq : HasDerivAt (fun t => (t - b) ^ 2) (2 * (x - b)) x := by
          simpa using hsub.pow 2
        convert hsq.const_mul 2 using 1
        ring
      convert (hA.add hB).sub hC using 1
      dsimp only [g']; ring
    have hg'_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt g' (1 / x + 1 / (1 - x) - 4) x := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have h1x : 0 < 1 - x := by linarith [hx.2]
      have hA : HasDerivAt (fun t => Real.log (t / b)) (1 / x) x := by
        have h1' : HasDerivAt (fun t => t / b) (1 / b) x := by
          simpa using (hasDerivAt_id x).div_const b
        convert h1'.log (div_pos hx0 hb0).ne' using 1
        field_simp [hx0.ne', hb0.ne']
      have hB : HasDerivAt (fun t => Real.log ((1 - t) / (1 - b))) (-1 / (1 - x)) x := by
        have h0' : HasDerivAt (fun t => 1 - t) (-1) x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        have h1' : HasDerivAt (fun t => (1 - t) / (1 - b)) ((-1) / (1 - b)) x :=
          h0'.div_const (1 - b)
        convert h1'.log (div_pos h1x h1b).ne' using 1
        field_simp [h1x.ne', h1b.ne']
      have hC : HasDerivAt (fun t => 4 * (t - b)) 4 x := by
        simpa using ((hasDerivAt_id x).sub_const b).const_mul 4
      convert (hA.sub hB).sub hC using 1
      ring
    have hg'_mono : MonotoneOn g' (Set.Ioo 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
        (fun x hx => (hg'_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hg'_deriv x (interior_subset hx)).hasDerivWithinAt)
        (fun x hx => by
          have hx' := interior_subset hx
          have hx0 : 0 < x := hx'.1
          have h1x : 0 < 1 - x := by linarith [hx'.2]
          have h4 : 4 * (x * (1 - x)) ≤ 1 := by nlinarith [sq_nonneg (2 * x - 1)]
          have hdiv : 4 ≤ 1 / x + 1 / (1 - x) := by
            have hsum : 1 / x + 1 / (1 - x) = 1 / (x * (1 - x)) := by
              field_simp [hx0.ne', h1x.ne']; ring
            rw [hsum, le_div_iff₀ (mul_pos hx0 h1x)]
            exact h4
          linarith)
    have hgb : g b = 0 := by simp [g, div_self hb0.ne', div_self h1b.ne']
    have hg'b : g' b = 0 := by simp [g', div_self hb0.ne', div_self h1b.ne']
    -- Handle boundary cases a = 0 and a = 1 directly via elementary log inequality
    rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · -- a = 0: need 2 * b^2 ≤ -log(1 - b)
      have h0 : 0 ≤ -Real.log (1 - b) - 2 * b ^ 2 := by
        -- Consider k(t) = -log(1 - t) - 2 * t^2 on [0, b], k(0) = 0, k'(t) = 1/(1-t) - 4t ≥ 0
        set k : ℝ → ℝ := fun t => -Real.log (1 - t) - 2 * t ^ 2
        have hk_deriv : ∀ t ∈ Set.Icc (0 : ℝ) b, HasDerivAt k (1 / (1 - t) - 4 * t) t := by
          intro t ht
          have h1t : 0 < 1 - t := by linarith [ht.2, hb_lt]
          have h1' : HasDerivAt (fun x => 1 - x) (-1) t := by
            simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
          have h2' : HasDerivAt (fun x => -Real.log (1 - x)) (1 / (1 - t)) t := by
            convert (h1'.log h1t.ne').neg using 1; ring
          have h3' : HasDerivAt (fun x => 2 * x ^ 2) (4 * t) t := by
            convert (hasDerivAt_pow 2 t).const_mul 2 using 1; ring
          exact h2'.sub h3'
        have hk_mono : MonotoneOn k (Set.Icc 0 b) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b)
            (fun t ht => (hk_deriv t ht).continuousAt.continuousWithinAt)
            (fun t ht => (hk_deriv t (interior_subset ht)).hasDerivWithinAt)
            (fun t ht => by
              have ht' := interior_subset ht
              have h1t : 0 < 1 - t := by linarith [ht'.2, hb_lt]
              have h4 : 4 * t * (1 - t) ≤ 1 := by nlinarith [sq_nonneg (2 * t - 1)]
              have : 4 * t ≤ 1 / (1 - t) := by rw [le_div_iff₀ h1t]; exact h4
              linarith)
        have hle := hk_mono ⟨le_rfl, hb0.le⟩ ⟨hb0.le, le_rfl⟩ hb0.le
        simp only [k, sub_zero, Real.log_one, neg_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hle
        exact hle
      have hlog_eq : Real.log (1 / (1 - b)) = -Real.log (1 - b) := by
        rw [Real.log_div one_ne_zero h1b.ne', Real.log_one, zero_sub]
      simp only [lt_irrefl, ↓reduceIte, zero_lt_one, sub_zero, one_mul, zero_add, hlog_eq]
      linarith
    · rcases eq_or_lt_of_le ha1 with rfl | ha_lt
      · -- a = 1: need 2 * (1 - b)^2 ≤ -log b
        have h1' : 0 ≤ -Real.log b - 2 * (1 - b) ^ 2 := by
          set k : ℝ → ℝ := fun t => -Real.log t - 2 * (1 - t) ^ 2
          have hk_deriv : ∀ t ∈ Set.Icc b 1, HasDerivAt k (-1 / t + 4 * (1 - t)) t := by
            intro t ht
            have ht0 : 0 < t := lt_of_lt_of_le hb0 ht.1
            have hA : HasDerivAt (fun x => -Real.log x) (-1 / t) t := by
              convert (Real.hasDerivAt_log ht0.ne').neg using 1; ring
            have hB : HasDerivAt (fun x => 2 * (1 - x) ^ 2) (-4 * (1 - t)) t := by
              have hsub : HasDerivAt (fun x => 1 - x) (-1) t := by
                simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
              convert (hsub.pow 2).const_mul 2 using 1; ring
            convert hA.sub hB using 1; ring
          have hk_anti : AntitoneOn k (Set.Icc b 1) :=
            antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc b 1)
              (fun t ht => (hk_deriv t ht).continuousAt.continuousWithinAt)
              (fun t ht => (hk_deriv t (interior_subset ht)).hasDerivWithinAt)
              (fun t ht => by
                have ht' := interior_subset ht
                have ht0 : 0 < t := lt_of_lt_of_le hb0 ht'.1
                have h4 : 4 * (1 - t) * t ≤ 1 := by nlinarith [sq_nonneg (2 * t - 1)]
                have hdiv : 4 * (1 - t) ≤ 1 / t := by rw [le_div_iff₀ ht0]; exact h4
                have hneg : -1 / t = -(1 / t) := by ring
                linarith)
          have hle := hk_anti ⟨le_rfl, hb_lt.le⟩ ⟨hb_lt.le, le_rfl⟩ hb_lt.le
          simp only [k, Real.log_one, neg_zero, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hle
          exact hle
        have hlog_eq : Real.log (1 / b) = -Real.log b := by
          rw [Real.log_div one_ne_zero hb0.ne', Real.log_one, zero_sub]
        simp only [zero_lt_one, ↓reduceIte, one_mul, lt_irrefl, add_zero, hlog_eq]
        linarith
      · -- Interior case a ∈ (0, 1)
        simp only [ha_pos, ha_lt, ↓reduceIte]
        suffices hga : 0 ≤ g a by dsimp only [g] at hga; linarith
        rcases le_total b a with hba | hab
        · have hg_mono : MonotoneOn g (Set.Icc b a) :=
            monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc b a)
              (fun x hx => (hg_deriv x ⟨lt_of_lt_of_le hb0 hx.1, lt_of_le_of_lt hx.2 ha_lt⟩).continuousAt.continuousWithinAt)
              (fun x hx => (hg_deriv x ⟨lt_of_lt_of_le hb0 (interior_subset hx).1,
                lt_of_le_of_lt (interior_subset hx).2 ha_lt⟩).hasDerivWithinAt)
              (fun x hx => by
                have hx' := interior_subset hx
                have hle := hg'_mono ⟨hb0, hb_lt⟩
                  ⟨lt_of_lt_of_le hb0 hx'.1, lt_of_le_of_lt hx'.2 ha_lt⟩ hx'.1
                linarith)
          have := hg_mono ⟨le_rfl, hba⟩ ⟨hba, le_rfl⟩ hba
          linarith
        · have hg_anti : AntitoneOn g (Set.Icc a b) :=
            antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
              (fun x hx => (hg_deriv x ⟨lt_of_lt_of_le ha_pos hx.1, lt_of_le_of_lt hx.2 hb_lt⟩).continuousAt.continuousWithinAt)
              (fun x hx => (hg_deriv x ⟨lt_of_lt_of_le ha_pos (interior_subset hx).1,
                lt_of_le_of_lt (interior_subset hx).2 hb_lt⟩).hasDerivWithinAt)
              (fun x hx => by
                have hx' := interior_subset hx
                have hle := hg'_mono
                  ⟨lt_of_lt_of_le ha_pos hx'.1, lt_of_le_of_lt hx'.2 hb_lt⟩ ⟨hb0, hb_lt⟩ hx'.2
                linarith)
          have := hg_anti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
          linarith

lemma pinsker_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (p q : ι → ℝ)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1)
    (hqpos : ∀ i ∈ s, 0 < q i) (hq1 : ∑ i ∈ s, q i = 1) :
    (∑ i ∈ s, |p i - q i|) ^ 2 ≤
      2 * ∑ i ∈ s, if 0 < p i then p i * Real.log (p i / q i) else 0 := by
  classical
  let A := s.filter (fun i => q i ≤ p i)
  let B := s.filter (fun i => ¬ q i ≤ p i)
  have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hAB_union : A ∪ B = s := by
    ext i
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    by_cases h : q i ≤ p i <;> simp [h]
  set PA := ∑ i ∈ A, p i
  set PB := ∑ i ∈ B, p i
  set QA := ∑ i ∈ A, q i
  set QB := ∑ i ∈ B, q i
  have hP_sum : PA + PB = 1 := by
    rw [← Finset.sum_union hAB_disj, hAB_union, hp1]
  have hQ_sum : QA + QB = 1 := by
    rw [← Finset.sum_union hAB_disj, hAB_union, hq1]
  have hL1 : ∑ i ∈ s, |p i - q i| = 2 * (PA - QA) := by
    rw [← hAB_union, Finset.sum_union hAB_disj]
    have hA : ∑ i ∈ A, |p i - q i| = PA - QA := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hge : q i ≤ p i := (Finset.mem_filter.mp hi).2
      exact abs_of_nonneg (sub_nonneg.mpr hge)
    have hB : ∑ i ∈ B, |p i - q i| = QB - PB := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hlt : p i < q i := not_le.mp (Finset.mem_filter.mp hi).2
      rw [abs_of_neg (sub_neg.mpr hlt)]; ring
    rw [hA, hB]; linarith
  rw [hL1]
  have hKL_split : (∑ i ∈ s, if 0 < p i then p i * Real.log (p i / q i) else 0) =
      (∑ i ∈ A, if 0 < p i then p i * Real.log (p i / q i) else 0) +
      (∑ i ∈ B, if 0 < p i then p i * Real.log (p i / q i) else 0) := by
    rw [← Finset.sum_union hAB_disj, hAB_union]
  rw [hKL_split]
  have hPA0 : 0 ≤ PA := Finset.sum_nonneg (fun i hi => hp0 i (Finset.mem_of_mem_filter i hi))
  have hPB0 : 0 ≤ PB := Finset.sum_nonneg (fun i hi => hp0 i (Finset.mem_of_mem_filter i hi))
  have hPA1 : PA ≤ 1 := by linarith
  have hQA_le_PA : QA ≤ PA :=
    Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
  have hQA0 : 0 ≤ QA := Finset.sum_nonneg (fun i hi => (hqpos i (Finset.mem_of_mem_filter i hi)).le)
  have hQB0 : 0 ≤ QB := Finset.sum_nonneg (fun i hi => (hqpos i (Finset.mem_of_mem_filter i hi)).le)
  have hQA1 : QA ≤ 1 := by linarith
  by_cases hPA_zero : PA = 0
  · have hQA_zero : QA = 0 := le_antisymm (by linarith) hQA0
    have hKL0 : 0 ≤ ∑ i ∈ s, if 0 < p i then p i * Real.log (p i / q i) else 0 := by
      have hls := log_sum_ineq_finset s p q hp0 hqpos (by linarith)
      simp only [hp1, hq1, div_one, Real.log_one, mul_zero] at hls
      exact hls
    rw [← hKL_split, hPA_zero, hQA_zero]
    linarith
  · have hPA_pos : 0 < PA := lt_of_le_of_ne hPA0 (Ne.symm hPA_zero)
    have hQA_pos : 0 < QA := by
      have hex : ∃ i ∈ A, 0 < p i := by
        by_contra h; push_neg at h
        linarith [Finset.sum_eq_zero (fun i hi => le_antisymm (h i hi) (hp0 i (Finset.mem_of_mem_filter i hi)))]
      rcases hex with ⟨i₀, hi₀, _⟩
      exact lt_of_lt_of_le (hqpos i₀ (Finset.mem_of_mem_filter i₀ hi₀))
        (Finset.single_le_sum (fun j hj => (hqpos j (Finset.mem_of_mem_filter j hj)).le) hi₀)
    have hDA : PA * Real.log (PA / QA) ≤
        ∑ i ∈ A, if 0 < p i then p i * Real.log (p i / q i) else 0 :=
      log_sum_ineq_finset A p q
        (fun i hi => hp0 i (Finset.mem_of_mem_filter i hi))
        (fun i hi => hqpos i (Finset.mem_of_mem_filter i hi)) hPA_pos
    by_cases hPB_zero : PB = 0
    · have hPA_one : PA = 1 := by linarith
      have hDB_zero : ∑ i ∈ B, (if 0 < p i then p i * Real.log (p i / q i) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        have hpi0 : p i = 0 := by
          by_contra hne
          have hpos : 0 < p i := lt_of_le_of_ne (hp0 i (Finset.mem_of_mem_filter i hi)) (Ne.symm hne)
          have hle := Finset.single_le_sum (fun j hj => hp0 j (Finset.mem_of_mem_filter j hj)) hi
          linarith
        simp [hpi0]
      have hbp := binary_pinsker hPA0 hPA1 hQA_pos hQA1 (fun _ => hPA_one)
      simp only [hPA_one, zero_lt_one, ↓reduceIte, lt_irrefl, add_zero] at hbp
      rw [hPA_one] at hDA ⊢
      rw [hDB_zero, add_zero]
      linarith
    · have hPB_pos : 0 < PB := lt_of_le_of_ne hPB0 (Ne.symm hPB_zero)
      have hPA_lt : PA < 1 := by linarith
      have hQB_pos : 0 < QB := by
        have hex : ∃ i ∈ B, 0 < p i := by
          by_contra h; push_neg at h
          linarith [Finset.sum_eq_zero (fun i hi => le_antisymm (h i hi) (hp0 i (Finset.mem_of_mem_filter i hi)))]
        rcases hex with ⟨i₀, hi₀, _⟩
        exact lt_of_lt_of_le (hqpos i₀ (Finset.mem_of_mem_filter i₀ hi₀))
          (Finset.single_le_sum (fun j hj => (hqpos j (Finset.mem_of_mem_filter j hj)).le) hi₀)
      have hQA_lt : QA < 1 := by linarith
      have hDB : PB * Real.log (PB / QB) ≤
          ∑ i ∈ B, if 0 < p i then p i * Real.log (p i / q i) else 0 :=
        log_sum_ineq_finset B p q
          (fun i hi => hp0 i (Finset.mem_of_mem_filter i hi))
          (fun i hi => hqpos i (Finset.mem_of_mem_filter i hi)) hPB_pos
      have hbp := binary_pinsker hPA0 hPA1 hQA_pos hQA1 (fun h1 => absurd h1 hQA_lt.ne)
      simp only [hPA_pos, hPA_lt, ↓reduceIte] at hbp
      have hPB_eq : PB = 1 - PA := by linarith
      have hQB_eq : QB = 1 - QA := by linarith
      rw [hPB_eq, hQB_eq] at hDB
      linarith

-- Step-size sum bounds (Gamma and A_2)

lemma rpow_step_upper {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (j : ℕ) :
    ((j + 1 : ℝ) ^ (-p)) ≤ (((j + 1 : ℝ) ^ (1 - p)) - (j : ℝ) ^ (1 - p)) / (1 - p) := by
  have h1p : 0 < 1 - p := by linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [Nat.cast_zero, zero_add, Real.one_rpow, Real.zero_rpow h1p.ne', sub_zero]
    rw [le_div_iff₀ h1p]; linarith
  · have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have hjlt : (j : ℝ) < (j + 1 : ℝ) := by linarith
    set f : ℝ → ℝ := fun t => t ^ (1 - p) / (1 - p)
    have hf_deriv : ∀ t ∈ Set.Icc (j : ℝ) (j + 1), HasDerivAt f (t ^ (-p)) t := by
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hjpos ht.1
      have hd := Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl htpos.ne')
      convert hd.div_const (1 - p) using 1
      have hsub : 1 - p - 1 = -p := by ring
      rw [hsub]
      field_simp [h1p.ne']
    have hmvt := exists_deriv_eq_slope f hjlt
      (fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hf_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
    rcases hmvt with ⟨ξ, hξ, hslope⟩
    rw [(hf_deriv ξ ⟨hξ.1.le, hξ.2.le⟩).deriv] at hslope
    have hξ_pos : 0 < ξ := lt_trans hjpos hξ.1
    have hpow : (j + 1 : ℝ) ^ (-p) ≤ ξ ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by linarith)
    have hdiff : (j + 1 : ℝ) - (j : ℝ) = 1 := by ring
    rw [hdiff, div_one] at hslope
    dsimp only [f] at hslope
    rw [← sub_div] at hslope
    linarith

lemma Gamma_le (M : TabularInstance nX nA) (k : ℕ) :
    Gamma M k ≤ (M.c / (1 - M.b)) * (k : ℝ) ^ (1 - M.b) := by
  unfold Gamma stepSize
  rw [← Finset.mul_sum]
  have h1b : 0 < 1 - M.b := by linarith [M.hb_lt]
  have hb0 : 0 < M.b := by linarith [M.hb_gt]
  have hsum : ∑ j ∈ Finset.range k, (j + 1 : ℝ) ^ (-M.b) ≤ (k : ℝ) ^ (1 - M.b) / (1 - M.b) := by
    calc ∑ j ∈ Finset.range k, (j + 1 : ℝ) ^ (-M.b)
        ≤ ∑ j ∈ Finset.range k, (((j + 1 : ℝ) ^ (1 - M.b) - (j : ℝ) ^ (1 - M.b)) / (1 - M.b)) :=
          Finset.sum_le_sum (fun j _ => rpow_step_upper hb0 M.hb_lt j)
      _ = (∑ j ∈ Finset.range k, (((j + 1 : ℕ) : ℝ) ^ (1 - M.b) - (j : ℝ) ^ (1 - M.b))) /
            (1 - M.b) := by
          simp_rw [div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
          rw [← Finset.sum_mul]
      _ = ((k : ℝ) ^ (1 - M.b) - (0 : ℝ) ^ (1 - M.b)) / (1 - M.b) := by
          rw [Finset.sum_range_sub (fun j : ℕ => (j : ℝ) ^ (1 - M.b)) k]
          simp
      _ = (k : ℝ) ^ (1 - M.b) / (1 - M.b) := by
          rw [Real.zero_rpow h1b.ne', sub_zero]
  calc M.c * ∑ j ∈ Finset.range k, (j + 1 : ℝ) ^ (-M.b)
      ≤ M.c * ((k : ℝ) ^ (1 - M.b) / (1 - M.b)) := mul_le_mul_of_nonneg_left hsum M.hc_pos.le
    _ = (M.c / (1 - M.b)) * (k : ℝ) ^ (1 - M.b) := by ring

lemma Gamma_sub_ge (M : TabularInstance nX nA) {m k : ℕ} (hmk : m ≤ k) :
    M.c * ((k - m : ℕ) : ℝ) * (k : ℝ) ^ (-M.b) ≤ Gamma M k - Gamma M m := by
  unfold Gamma
  have hsplit : ∑ j ∈ Finset.range k, stepSize M j - ∑ j ∈ Finset.range m, stepSize M j =
      ∑ j ∈ Finset.Ico m k, stepSize M j := by
    have := Finset.sum_range_add_sum_Ico (fun j => stepSize M j) hmk
    linarith
  rw [hsplit]
  have hterm : ∀ j ∈ Finset.Ico m k, M.c * (k : ℝ) ^ (-M.b) ≤ stepSize M j := by
    intro j hj
    unfold stepSize
    have hjk : j + 1 ≤ k := (Finset.mem_Ico.mp hj).2
    have hpos : (0 : ℝ) < (j + 1 : ℝ) := by positivity
    have hle : (j + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    have hpow : (k : ℝ) ^ (-M.b) ≤ (j + 1 : ℝ) ^ (-M.b) :=
      Real.rpow_le_rpow_of_nonpos hpos hle (by linarith [M.hb_gt])
    exact mul_le_mul_of_nonneg_left hpow M.hc_pos.le
  calc M.c * ((k - m : ℕ) : ℝ) * (k : ℝ) ^ (-M.b)
      = ((Finset.Ico m k).card : ℝ) * (M.c * (k : ℝ) ^ (-M.b)) := by
          rw [Nat.card_Ico]; ring
    _ = ∑ _j ∈ Finset.Ico m k, M.c * (k : ℝ) ^ (-M.b) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.Ico m k, stepSize M j := Finset.sum_le_sum hterm

lemma Gamma_ge (M : TabularInstance nX nA) {k : ℕ} (hk : 1 ≤ k) :
    M.c * (k : ℝ) ^ (1 - M.b) ≤ Gamma M k := by
  have h := Gamma_sub_ge M (Nat.zero_le k)
  simp only [Nat.sub_zero, Gamma, Finset.range_zero, Finset.sum_empty, sub_zero] at h
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hrw : (k : ℝ) * (k : ℝ) ^ (-M.b) = (k : ℝ) ^ (1 - M.b) := by
    have heq : (1 : ℝ) + -M.b = 1 - M.b := by ring
    rw [← heq, Real.rpow_one_add' hkpos.le (by linarith [M.hb_lt])]
  have h1 : M.c * (k : ℝ) * (k : ℝ) ^ (-M.b) = M.c * (k : ℝ) ^ (1 - M.b) := by
    rw [mul_assoc, hrw]
  unfold Gamma
  linarith

lemma rpow_sq_step_upper {q : ℝ} (hq : 0 < q) {j : ℕ} (hj : 1 ≤ j) :
    ((j + 1 : ℝ) ^ (-(1 + q))) ≤ ((j : ℝ) ^ (-q) - (j + 1 : ℝ) ^ (-q)) / q := by
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hjlt : (j : ℝ) < (j + 1 : ℝ) := by linarith
  set f : ℝ → ℝ := fun t => -(t ^ (-q)) / q
  have hf_deriv : ∀ t ∈ Set.Icc (j : ℝ) (j + 1), HasDerivAt f (t ^ (-(1 + q))) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hjpos ht.1
    have hd := (Real.hasDerivAt_rpow_const (p := -q) (Or.inl htpos.ne')).neg.div_const q
    convert hd using 1
    have hexp : -q - 1 = -(1 + q) := by ring
    rw [hexp]
    field_simp [hq.ne']
  have hmvt := exists_deriv_eq_slope f hjlt
    (fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
  rcases hmvt with ⟨ξ, hξ, hslope⟩
  rw [(hf_deriv ξ ⟨hξ.1.le, hξ.2.le⟩).deriv] at hslope
  have hξ_pos : 0 < ξ := lt_trans hjpos hξ.1
  have hpow : (j + 1 : ℝ) ^ (-(1 + q)) ≤ ξ ^ (-(1 + q)) :=
    Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by linarith)
  have hdiff : (j + 1 : ℝ) - (j : ℝ) = 1 := by ring
  rw [hdiff, div_one] at hslope
  have halg : f (j + 1) - f j = ((j : ℝ) ^ (-q) - (j + 1 : ℝ) ^ (-q)) / q := by
    dsimp only [f]; ring
  linarith

lemma sum_stepSize_sq_Ico_le (M : TabularInstance nX nA) {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    ∑ j ∈ Finset.Ico m k, (stepSize M j) ^ 2 ≤
      (M.c ^ 2 / (2 * M.b - 1)) * (m : ℝ) ^ (-(2 * M.b - 1)) := by
  have hq : 0 < 2 * M.b - 1 := by linarith [M.hb_gt]
  have hterm : ∀ j ∈ Finset.Ico m k,
      (stepSize M j) ^ 2 ≤ M.c ^ 2 * (((j : ℝ) ^ (-(2 * M.b - 1)) -
        ((j + 1 : ℕ) : ℝ) ^ (-(2 * M.b - 1))) / (2 * M.b - 1)) := by
    intro j hj
    have hj1 : 1 ≤ j := le_trans hm (Finset.mem_Ico.mp hj).1
    have hpos : (0 : ℝ) < (j + 1 : ℝ) := by positivity
    have hsq : (stepSize M j) ^ 2 = M.c ^ 2 * ((j + 1 : ℝ) ^ (-(1 + (2 * M.b - 1)))) := by
      unfold stepSize
      rw [mul_pow, ← Real.rpow_natCast ((j + 1 : ℝ) ^ (-M.b)) 2,
        ← Real.rpow_mul hpos.le]
      congr 2; push_cast; ring
    rw [hsq, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (rpow_sq_step_upper hq hj1) (sq_nonneg M.c)
  calc ∑ j ∈ Finset.Ico m k, (stepSize M j) ^ 2
      ≤ ∑ j ∈ Finset.Ico m k, M.c ^ 2 * (((j : ℝ) ^ (-(2 * M.b - 1)) -
          ((j + 1 : ℕ) : ℝ) ^ (-(2 * M.b - 1))) / (2 * M.b - 1)) := Finset.sum_le_sum hterm
    _ = (M.c ^ 2 / (2 * M.b - 1)) *
          ∑ j ∈ Finset.Ico m k, ((j : ℝ) ^ (-(2 * M.b - 1)) -
            ((j + 1 : ℕ) : ℝ) ^ (-(2 * M.b - 1))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
    _ = (M.c ^ 2 / (2 * M.b - 1)) *
          ((m : ℝ) ^ (-(2 * M.b - 1)) - (k : ℝ) ^ (-(2 * M.b - 1))) := by
        congr 1
        have htele : ∀ n, m ≤ n →
            ∑ j ∈ Finset.Ico m n, ((j : ℝ) ^ (-(2 * M.b - 1)) -
              ((j + 1 : ℕ) : ℝ) ^ (-(2 * M.b - 1))) =
              (m : ℝ) ^ (-(2 * M.b - 1)) - (n : ℝ) ^ (-(2 * M.b - 1)) := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => simp
          | succ n hn ih =>
              rw [Finset.sum_Ico_succ_top hn, ih]; ring
        exact htele k hmk
    _ ≤ (M.c ^ 2 / (2 * M.b - 1)) * (m : ℝ) ^ (-(2 * M.b - 1)) := by
        have hk0 : 0 ≤ (k : ℝ) ^ (-(2 * M.b - 1)) :=
          Real.rpow_nonneg (Nat.cast_nonneg k) _
        have hfac : 0 ≤ M.c ^ 2 / (2 * M.b - 1) := div_nonneg (sq_nonneg _) hq.le
        nlinarith

def A2Bound (M : TabularInstance nX nA) : ℝ :=
  M.c ^ 2 * (1 + 1 / (2 * M.b - 1))

lemma A2Bound_pos (M : TabularInstance nX nA) : 0 < A2Bound M := by
  unfold A2Bound
  have hq : 0 < 2 * M.b - 1 := by linarith [M.hb_gt]
  have hc2 : 0 < M.c ^ 2 := sq_pos_of_pos M.hc_pos
  positivity

lemma sum_stepSize_sq_range_le (M : TabularInstance nX nA) (k : ℕ) :
    ∑ j ∈ Finset.range k, (stepSize M j) ^ 2 ≤ A2Bound M := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [A2Bound_pos M |>.le]
  · have hsplit : ∑ j ∈ Finset.range k, (stepSize M j) ^ 2 =
        (stepSize M 0) ^ 2 + ∑ j ∈ Finset.Ico 1 k, (stepSize M j) ^ 2 := by
      have h1 := Finset.sum_range_add_sum_Ico (fun j => (stepSize M j) ^ 2) hk
      simp only [Finset.range_one, Finset.sum_singleton] at h1
      linarith
    rw [hsplit]
    have h0 : (stepSize M 0) ^ 2 = M.c ^ 2 := by
      unfold stepSize; simp
    have htail := sum_stepSize_sq_Ico_le M (m := 1) (k := k) le_rfl hk
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at htail
    unfold A2Bound
    have halg : M.c ^ 2 * (1 + 1 / (2 * M.b - 1)) = M.c ^ 2 + M.c ^ 2 / (2 * M.b - 1) := by ring
    linarith

-- Elementary log-vs-power bound and super-polynomial decay
lemma log_le_rpow_div {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x ≤ x ^ a / a := by
  have h1 : Real.log (x ^ a) ≤ x ^ a - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx a)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ ha]
  linarith

lemma superPolySmall_exp_combo {c₁ c₂ q : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq : 0 < q) :
    IsSuperPolySmall (fun k =>
      Real.exp (-c₁ * (Real.log (k : ℝ)) ^ 2) + 2 * Real.exp (-c₂ * (k : ℝ) ^ q)) := by
  intro p ε hε
  set A := max (2 * |p| / c₁ + 1) (Real.sqrt (2 * max 0 (Real.log (2 / ε)) / c₁) + 1)
  set B := max (4 * |p| / (c₂ * q) + 1)
    (Real.sqrt (2 * max 0 (Real.log (4 / ε)) / c₂) + 1)
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity : (0 : ℝ) < 4 * |p| / (c₂ * q) + 1) (le_max_left _ _)
  set K := max 2 (max (Nat.ceil (Real.exp A)) (Nat.ceil (B ^ (2 / q)) + 1))
  refine ⟨K, fun k hk => ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hk2)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hk2)
  have hlog_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
  have hkp : (k : ℝ) ^ (-p) = Real.exp (-p * Real.log (k : ℝ)) := by
    rw [Real.rpow_def_of_pos hkpos]; congr 1; ring
  have hpart1 : Real.exp (-c₁ * (Real.log (k : ℝ)) ^ 2) ≤ (ε / 2) * (k : ℝ) ^ (-p) := by
    have hkA : Real.exp A ≤ (k : ℝ) := by
      have hle : Nat.ceil (Real.exp A) ≤ k :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
    have hlogA : A ≤ Real.log (k : ℝ) := by
      rw [← Real.log_exp A]
      exact Real.log_le_log (Real.exp_pos A) hkA
    have hA1 : 2 * |p| / c₁ ≤ Real.log (k : ℝ) := by
      linarith [le_trans (le_max_left _ _) hlogA]
    have hA2 : Real.sqrt (2 * max 0 (Real.log (2 / ε)) / c₁) ≤ Real.log (k : ℝ) := by
      linarith [le_trans (le_max_right _ _) hlogA]
    have h1 : |p| * Real.log (k : ℝ) ≤ (c₁ / 2) * (Real.log (k : ℝ)) ^ 2 := by
      rw [div_le_iff₀ hc₁] at hA1
      nlinarith
    have h2 : Real.log (2 / ε) ≤ (c₁ / 2) * (Real.log (k : ℝ)) ^ 2 := by
      have harg0 : 0 ≤ 2 * max 0 (Real.log (2 / ε)) / c₁ := by positivity
      have hsq : 2 * max 0 (Real.log (2 / ε)) / c₁ ≤ (Real.log (k : ℝ)) ^ 2 := by
        rw [← Real.sq_sqrt harg0]
        exact sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * max 0 (Real.log (2 / ε)) / c₁)]) hA2
      rw [div_le_iff₀ hc₁] at hsq
      linarith [le_max_right (0 : ℝ) (Real.log (2 / ε))]
    have hp_le : p * Real.log (k : ℝ) ≤ |p| * Real.log (k : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self p) hlog_nonneg
    have hexp_arg : -c₁ * (Real.log (k : ℝ)) ^ 2 ≤ -Real.log (2 / ε) + -p * Real.log (k : ℝ) := by
      linarith
    rw [hkp]
    have heq : (ε / 2) * Real.exp (-p * Real.log (k : ℝ)) =
        Real.exp (-Real.log (2 / ε) + -p * Real.log (k : ℝ)) := by
      rw [Real.exp_add, Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 2 / ε)]
      field_simp [hε.ne']
    rw [heq]
    exact Real.exp_le_exp.mpr hexp_arg
  have hpart2 : 2 * Real.exp (-c₂ * (k : ℝ) ^ q) ≤ (ε / 2) * (k : ℝ) ^ (-p) := by
    have hkB : B ^ (2 / q) ≤ (k : ℝ) := by
      have hle : Nat.ceil (B ^ (2 / q)) + 1 ≤ k :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast (Nat.le_of_succ_le hle))
    set u := (k : ℝ) ^ (q / 2)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hkpos _
    have hu_ge_B : B ≤ u := by
      have h1 : (B ^ (2 / q)) ^ (q / 2) ≤ (k : ℝ) ^ (q / 2) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hBpos.le _) hkB (by positivity)
      rw [← Real.rpow_mul hBpos.le] at h1
      have hmul : (2 / q) * (q / 2) = 1 := by field_simp [hq.ne']
      rw [hmul, Real.rpow_one] at h1
      exact h1
    have hu_sq : u ^ 2 = (k : ℝ) ^ q := by
      dsimp only [u]
      rw [← Real.rpow_natCast ((k : ℝ) ^ (q / 2)) 2, ← Real.rpow_mul hkpos.le]
      congr 1; push_cast; ring
    have hlog_le : Real.log (k : ℝ) ≤ 2 * u / q := by
      have := log_le_rpow_div hkpos (by positivity : 0 < q / 2)
      convert this using 1
      dsimp only [u]; ring
    have hB1 : 4 * |p| / (c₂ * q) ≤ u := by linarith [le_trans (le_max_left _ _) hu_ge_B]
    have hB2 : Real.sqrt (2 * max 0 (Real.log (4 / ε)) / c₂) ≤ u := by
      linarith [le_trans (le_max_right _ _) hu_ge_B]
    have h1 : |p| * Real.log (k : ℝ) ≤ (c₂ / 2) * u ^ 2 := by
      rw [div_le_iff₀ (mul_pos hc₂ hq)] at hB1
      have h1a : |p| * Real.log (k : ℝ) ≤ |p| * (2 * u / q) :=
        mul_le_mul_of_nonneg_left hlog_le (abs_nonneg p)
      have h1b : |p| * (2 * u / q) ≤ (c₂ / 2) * u ^ 2 := by
        have : |p| * (2 * u) ≤ (c₂ / 2) * u ^ 2 * q := by nlinarith
        rw [mul_div_assoc', div_le_iff₀ hq]
        exact this
      linarith
    have h2 : Real.log (4 / ε) ≤ (c₂ / 2) * u ^ 2 := by
      have harg0 : 0 ≤ 2 * max 0 (Real.log (4 / ε)) / c₂ := by positivity
      have hsq : 2 * max 0 (Real.log (4 / ε)) / c₂ ≤ u ^ 2 := by
        rw [← Real.sq_sqrt harg0]
        exact sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * max 0 (Real.log (4 / ε)) / c₂)]) hB2
      rw [div_le_iff₀ hc₂] at hsq
      linarith [le_max_right (0 : ℝ) (Real.log (4 / ε))]
    have hp_le : p * Real.log (k : ℝ) ≤ |p| * Real.log (k : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self p) hlog_nonneg
    have hexp_arg : -c₂ * (k : ℝ) ^ q ≤ -Real.log (4 / ε) + -p * Real.log (k : ℝ) := by
      rw [← hu_sq]; linarith
    rw [hkp]
    have heq : (ε / 4) * Real.exp (-p * Real.log (k : ℝ)) =
        Real.exp (-Real.log (4 / ε) + -p * Real.log (k : ℝ)) := by
      rw [Real.exp_add, Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 4 / ε)]
      field_simp [hε.ne']
    have hle : Real.exp (-c₂ * (k : ℝ) ^ q) ≤ (ε / 4) * Real.exp (-p * Real.log (k : ℝ)) := by
      rw [heq]; exact Real.exp_le_exp.mpr hexp_arg
    linarith
  linarith

-- ============================================================================
-- Section 3: Step 1 & Step 2 (Bellman Uniqueness, Lemma 1, and Lemma 2)
-- ============================================================================

lemma Pstep_nonneg (M : TabularInstance nX nA) :
    ∀ t r y, 0 ≤ Pstep M t r y
  | 0, r, y => M.hP_nonneg r y
  | t + 1, r, y => Finset.sum_nonneg (fun r' _ => mul_nonneg (Q_nonneg M r r') (Pstep_nonneg M t r' y))

lemma Pstep_sum (M : TabularInstance nX nA) :
    ∀ t r, ∑ y : Fin nX, Pstep M t r y = 1
  | 0, r => M.hP_sum r
  | t + 1, r => by
      change ∑ y : Fin nX, ∑ r' : Row nX nA, Q M r r' * Pstep M t r' y = 1
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, Pstep_sum M t, mul_one]
      exact Q_sum M r

lemma Pstep_le_one (M : TabularInstance nX nA) (t : ℕ) (r : Row nX nA) (y : Fin nX) :
    Pstep M t r y ≤ 1 := by
  rw [← Pstep_sum M t r]
  exact Finset.single_le_sum (fun z _ => Pstep_nonneg M t r z) (Finset.mem_univ y)

lemma geomMass_pos (M : TabularInstance nX nA) (t : ℕ) : 0 < geomMass M t := by
  unfold geomMass
  exact mul_pos (sub_pos.mpr M.hγ_lt) (pow_pos M.hγ_pos t)

lemma geomMass_hasSum (M : TabularInstance nX nA) : HasSum (geomMass M) 1 := by
  have h := hasSum_geometric_of_lt_one M.hγ_pos.le M.hγ_lt
  convert h.mul_left (1 - M.γ) using 1
  field_simp [(sub_pos.mpr M.hγ_lt).ne']

lemma muStar_summable (M : TabularInstance nX nA) (r : Row nX nA) (y : Fin nX) :
    Summable (fun t => geomMass M t * Pstep M t r y) :=
  Summable.of_nonneg_of_le
    (fun t => mul_nonneg (geomMass_pos M t).le (Pstep_nonneg M t r y))
    (fun t => mul_le_of_le_one_right (geomMass_pos M t).le (Pstep_le_one M t r y))
    (geomMass_hasSum M).summable

lemma muStar_hasSum (M : TabularInstance nX nA) (r : Row nX nA) (y : Fin nX) :
    HasSum (fun t => geomMass M t * Pstep M t r y) (muStar M r y) :=
  (muStar_summable M r y).hasSum

lemma muStar_nonneg (M : TabularInstance nX nA) (r : Row nX nA) (y : Fin nX) :
    0 ≤ muStar M r y :=
  tsum_nonneg (fun t => mul_nonneg (geomMass_pos M t).le (Pstep_nonneg M t r y))

lemma muStar_sum (M : TabularInstance nX nA) (r : Row nX nA) :
    ∑ y : Fin nX, muStar M r y = 1 := by
  have hsum : HasSum (fun t => ∑ y : Fin nX, geomMass M t * Pstep M t r y)
      (∑ y : Fin nX, muStar M r y) :=
    hasSum_sum (fun y _ => muStar_hasSum M r y)
  have hEq : (fun t => ∑ y : Fin nX, geomMass M t * Pstep M t r y) = geomMass M := by
    funext t
    rw [← Finset.mul_sum, Pstep_sum M t r, mul_one]
  rw [hEq] at hsum
  exact hsum.unique (geomMass_hasSum M)

lemma muStar_le_one (M : TabularInstance nX nA) (r : Row nX nA) (y : Fin nX) :
    muStar M r y ≤ 1 := by
  rw [← muStar_sum M r]
  exact Finset.single_le_sum (fun z _ => muStar_nonneg M r z) (Finset.mem_univ y)

lemma muStar_bellman (M : TabularInstance nX nA) :
    bellmanOp M (muStar M) = muStar M := by
  funext r y
  have h1 := muStar_hasSum M r y
  have htail := (hasSum_nat_add_iff' 1).mpr h1
  have hrhs : HasSum (fun t => geomMass M (t + 1) * Pstep M (t + 1) r y)
      (M.γ * ∑ r' : Row nX nA, Q M r r' * muStar M r' y) := by
    have hsum : HasSum (fun t => ∑ r' : Row nX nA, Q M r r' * (geomMass M t * Pstep M t r' y))
        (∑ r' : Row nX nA, Q M r r' * muStar M r' y) :=
      hasSum_sum (fun r' _ => (muStar_hasSum M r' y).mul_left (Q M r r'))
    convert hsum.mul_left M.γ using 1
    funext t
    rw [Finset.mul_sum]
    change (1 - M.γ) * M.γ ^ (t + 1) * (∑ r', Q M r r' * Pstep M t r' y) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r' _ => ?_)
    unfold geomMass
    rw [pow_succ]; ring
  have heq := htail.unique hrhs
  simp only [Finset.range_one, Finset.sum_singleton, geomMass, pow_zero, mul_one, Pstep] at heq
  unfold bellmanOp
  linarith

lemma bellmanOp_unique (M : TabularInstance nX nA) (μ : DistMat nX nA)
    (hμ : bellmanOp M μ = μ) : μ = muStar M := by
  haveI : Nonempty (Row nX nA × Fin nX) := ⟨⟨⟨0, M.hnX⟩, ⟨0, M.hnA⟩⟩, ⟨0, M.hnX⟩⟩
  let S : Finset (Row nX nA × Fin nX) := Finset.univ
  have hSne : S.Nonempty := Finset.univ_nonempty
  set E := S.sup' hSne (fun p => |μ p.1 p.2 - muStar M p.1 p.2|)
  have hle_E : ∀ r y, |μ r y - muStar M r y| ≤ E := fun r y =>
    Finset.le_sup' (fun p : Row nX nA × Fin nX => |μ p.1 p.2 - muStar M p.1 p.2|)
      (Finset.mem_univ (r, y))
  have hE_le : E ≤ M.γ * E := by
    refine Finset.sup'_le hSne _ (fun p _ => ?_)
    have h1 : μ p.1 p.2 = bellmanOp M μ p.1 p.2 := (congrFun (congrFun hμ p.1) p.2).symm
    have h2 : muStar M p.1 p.2 = bellmanOp M (muStar M) p.1 p.2 :=
      (congrFun (congrFun (muStar_bellman M) p.1) p.2).symm
    rw [h1, h2]
    unfold bellmanOp
    have hsub : ((1 - M.γ) * M.P p.1 p.2 + M.γ * ∑ r', Q M p.1 r' * μ r' p.2) -
        ((1 - M.γ) * M.P p.1 p.2 + M.γ * ∑ r', Q M p.1 r' * muStar M r' p.2) =
        M.γ * ∑ r', Q M p.1 r' * (μ r' p.2 - muStar M r' p.2) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, mul_sub]
      ring
    rw [hsub, abs_mul, abs_of_pos M.hγ_pos]
    calc M.γ * |∑ r', Q M p.1 r' * (μ r' p.2 - muStar M r' p.2)|
        ≤ M.γ * ∑ r', |Q M p.1 r' * (μ r' p.2 - muStar M r' p.2)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) M.hγ_pos.le
      _ ≤ M.γ * ∑ r', Q M p.1 r' * E := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r' _ => ?_)) M.hγ_pos.le
          rw [abs_mul, abs_of_nonneg (Q_nonneg M p.1 r')]
          exact mul_le_mul_of_nonneg_left (hle_E r' p.2) (Q_nonneg M p.1 r')
      _ = M.γ * E := by rw [← Finset.sum_mul, Q_sum M p.1, one_mul]
  have hE0 : E ≤ 0 := by nlinarith [M.hγ_lt]
  funext r y
  have habs : |μ r y - muStar M r y| ≤ 0 := le_trans (hle_E r y) hE0
  have hzero : |μ r y - muStar M r y| = 0 := le_antisymm habs (abs_nonneg _)
  linarith [abs_eq_zero.mp hzero]

-- Lemma 1(1): Reachability, gamma-independence of (Z), and support monotonicity

lemma muStar_pos_iff_exists_Pstep_pos (M : TabularInstance nX nA) (r : Row nX nA) (y : Fin nX) :
    0 < muStar M r y ↔ ∃ t : ℕ, 0 < Pstep M t r y := by
  constructor
  · intro hpos
    by_contra hall
    push_neg at hall
    have hzero : ∀ t, geomMass M t * Pstep M t r y = 0 := fun t => by
      have hp0 : Pstep M t r y = 0 := le_antisymm (hall t) (Pstep_nonneg M t r y)
      simp [hp0]
    have hm0 : muStar M r y = 0 := by
      unfold muStar; simp [hzero]
    linarith
  · rintro ⟨t, ht⟩
    have hterm : 0 < geomMass M t * Pstep M t r y := mul_pos (geomMass_pos M t) ht
    have hle : geomMass M t * Pstep M t r y ≤ muStar M r y :=
      (muStar_summable M r y).le_tsum t
        (fun i _ => mul_nonneg (geomMass_pos M i).le (Pstep_nonneg M i r y))
    linarith

lemma Pstep_eq_of_P_pi_eq (M₁ M₂ : TabularInstance nX nA)
    (hP : M₁.P = M₂.P) (hπ : M₁.π = M₂.π) :
    ∀ t, Pstep M₁ t = Pstep M₂ t
  | 0 => hP
  | t + 1 => by
      funext r y
      change ∑ r', Q M₁ r r' * Pstep M₁ t r' y = ∑ r', Q M₂ r r' * Pstep M₂ t r' y
      refine Finset.sum_congr rfl (fun r' _ => ?_)
      have hQ : Q M₁ r r' = Q M₂ r r' := by unfold Q; rw [hP, hπ]
      rw [hQ, Pstep_eq_of_P_pi_eq M₁ M₂ hP hπ t]

lemma HasZeroTarget_iff_unreachable (M : TabularInstance nX nA) :
    HasZeroTarget M ↔ ∃ r : Row nX nA, ∃ z : Fin nX, ∀ t : ℕ, Pstep M t r z = 0 := by
  unfold HasZeroTarget
  constructor
  · rintro ⟨r, z, hz⟩
    refine ⟨r, z, fun t => ?_⟩
    by_contra hne
    have hpos : 0 < Pstep M t r z := lt_of_le_of_ne (Pstep_nonneg M t r z) (Ne.symm hne)
    have hm := (muStar_pos_iff_exists_Pstep_pos M r z).mpr ⟨t, hpos⟩
    linarith
  · rintro ⟨r, z, hz⟩
    refine ⟨r, z, ?_⟩
    by_contra hne
    have hpos : 0 < muStar M r z := lt_of_le_of_ne (muStar_nonneg M r z) (Ne.symm hne)
    rcases (muStar_pos_iff_exists_Pstep_pos M r z).mp hpos with ⟨t, ht⟩
    linarith [hz t]

lemma HasZeroTarget_gamma_indep (M₁ M₂ : TabularInstance nX nA)
    (hP : M₁.P = M₂.P) (hπ : M₁.π = M₂.π) :
    HasZeroTarget M₁ ↔ HasZeroTarget M₂ := by
  rw [HasZeroTarget_iff_unreachable, HasZeroTarget_iff_unreachable]
  simp_rw [Pstep_eq_of_P_pi_eq M₁ M₂ hP hπ]

def suppSet (M : TabularInstance nX nA) (r : Row nX nA) : Finset (Fin nX) :=
  by classical exact Finset.univ.filter (fun y => 0 < muStar M r y)

def zeroSet (M : TabularInstance nX nA) (r : Row nX nA) : Finset (Fin nX) :=
  by classical exact Finset.univ.filter (fun y => muStar M r y = 0)

def suppCard (M : TabularInstance nX nA) (r : Row nX nA) : ℕ :=
  (suppSet M r).card

lemma mem_suppSet_iff (M : TabularInstance nX nA) (r : Row nX nA) (y : Fin nX) :
    y ∈ suppSet M r ↔ 0 < muStar M r y := by
  unfold suppSet; classical simp

lemma mem_zeroSet_iff (M : TabularInstance nX nA) (r : Row nX nA) (y : Fin nX) :
    y ∈ zeroSet M r ↔ muStar M r y = 0 := by
  unfold zeroSet; classical simp

lemma suppSet_nonempty (M : TabularInstance nX nA) (r : Row nX nA) :
    (suppSet M r).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hall : ∀ y : Fin nX, muStar M r y = 0 := fun y => by
    have hnot : y ∉ suppSet M r := by rw [h]; simp
    rw [mem_suppSet_iff] at hnot
    exact le_antisymm (not_lt.mp hnot) (muStar_nonneg M r y)
  have hsum : ∑ y : Fin nX, muStar M r y = 0 := Finset.sum_eq_zero (fun y _ => hall y)
  linarith [muStar_sum M r]

lemma suppCard_pos (M : TabularInstance nX nA) (r : Row nX nA) :
    0 < suppCard M r :=
  Finset.card_pos.mpr (suppSet_nonempty M r)

lemma P_eq_zero_of_muStar_eq_zero (M : TabularInstance nX nA)
    {r : Row nX nA} {z : Fin nX} (hz : muStar M r z = 0) : M.P r z = 0 := by
  have hbell : (1 - M.γ) * M.P r z + M.γ * ∑ r', Q M r r' * muStar M r' z = 0 := by
    have := congrFun (congrFun (muStar_bellman M) r) z
    unfold bellmanOp at this
    linarith
  have hterm1 : 0 ≤ (1 - M.γ) * M.P r z := mul_nonneg (sub_pos.mpr M.hγ_lt).le (M.hP_nonneg r z)
  have hterm2 : 0 ≤ M.γ * ∑ r', Q M r r' * muStar M r' z :=
    mul_nonneg M.hγ_pos.le (Finset.sum_nonneg (fun r' _ => mul_nonneg (Q_nonneg M r r') (muStar_nonneg M r' z)))
  have hmul0 : (1 - M.γ) * M.P r z = 0 := by linarith
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_pos.mpr M.hγ_lt).ne'

lemma muStar_eq_zero_of_Q_pos (M : TabularInstance nX nA)
    {r r' : Row nX nA} {z : Fin nX} (hQ : 0 < Q M r r') (hz : muStar M r z = 0) :
    muStar M r' z = 0 := by
  have hbell : (1 - M.γ) * M.P r z + M.γ * ∑ r'', Q M r r'' * muStar M r'' z = 0 := by
    have := congrFun (congrFun (muStar_bellman M) r) z
    unfold bellmanOp at this
    linarith
  have hterm1 : 0 ≤ (1 - M.γ) * M.P r z := mul_nonneg (sub_pos.mpr M.hγ_lt).le (M.hP_nonneg r z)
  have hsum0 : ∑ r'', Q M r r'' * muStar M r'' z = 0 := by
    have hnonneg : 0 ≤ ∑ r'', Q M r r'' * muStar M r'' z :=
      Finset.sum_nonneg (fun r'' _ => mul_nonneg (Q_nonneg M r r'') (muStar_nonneg M r'' z))
    nlinarith [M.hγ_pos]
  have hle : Q M r r' * muStar M r' z ≤ ∑ r'', Q M r r'' * muStar M r'' z :=
    Finset.single_le_sum (fun r'' _ => mul_nonneg (Q_nonneg M r r'') (muStar_nonneg M r'' z))
      (Finset.mem_univ r')
  have hmul0 : Q M r r' * muStar M r' z = 0 :=
    le_antisymm (by linarith) (mul_nonneg hQ.le (muStar_nonneg M r' z))
  exact (mul_eq_zero.mp hmul0).resolve_left hQ.ne'

lemma zeroSet_mono (M : TabularInstance nX nA) {r r' : Row nX nA} (hQ : 0 < Q M r r') :
    zeroSet M r ⊆ zeroSet M r' := by
  intro z hz
  rw [mem_zeroSet_iff] at hz ⊢
  exact muStar_eq_zero_of_Q_pos M hQ hz

lemma support_mono (M : TabularInstance nX nA) {r r' : Row nX nA} (hQ : 0 < Q M r r') :
    suppSet M r' ⊆ suppSet M r := by
  intro y hy
  rw [mem_suppSet_iff] at hy ⊢
  by_contra hle
  have hz : muStar M r y = 0 := le_antisymm (not_lt.mp hle) (muStar_nonneg M r y)
  linarith [muStar_eq_zero_of_Q_pos M hQ hz]

lemma suppCard_mono (M : TabularInstance nX nA) {r r' : Row nX nA} (hQ : 0 < Q M r r') :
    suppCard M r' ≤ suppCard M r :=
  Finset.card_le_card (support_mono M hQ)

def posEntries (M : TabularInstance nX nA) : Finset (Row nX nA × Fin nX) :=
  by classical exact Finset.univ.filter (fun p => 0 < muStar M p.1 p.2)

lemma posEntries_nonempty (M : TabularInstance nX nA) : (posEntries M).Nonempty := by
  let r₀ : Row nX nA := ⟨⟨0, M.hnX⟩, ⟨0, M.hnA⟩⟩
  rcases suppSet_nonempty M r₀ with ⟨y₀, hy₀⟩
  refine ⟨(r₀, y₀), ?_⟩
  unfold posEntries
  classical
  simpa using (mem_suppSet_iff M r₀ y₀).mp hy₀

def pMin (M : TabularInstance nX nA) : ℝ :=
  (posEntries M).inf' (posEntries_nonempty M) (fun p => muStar M p.1 p.2)

lemma pMin_pos (M : TabularInstance nX nA) : 0 < pMin M := by
  unfold pMin
  rw [Finset.lt_inf'_iff]
  intro p hp
  unfold posEntries at hp
  classical
  exact (Finset.mem_filter.mp hp).2

lemma pMin_le (M : TabularInstance nX nA) {r : Row nX nA} {y : Fin nX}
    (hy : 0 < muStar M r y) : pMin M ≤ muStar M r y := by
  unfold pMin
  refine Finset.inf'_le (s := posEntries M) (b := (r, y))
    (fun p : Row nX nA × Fin nX => muStar M p.1 p.2) ?_
  unfold posEntries
  classical
  simp [hy]

-- Lemma 1(2): Exact characterization of zero backup variance and gamma-independence of (V)

def DetOneStepToAbsorbing (M : TabularInstance nX nA) (r : Row nX nA) : Prop :=
  ∃ x₁ x₂ : Fin nX,
    M.P r x₁ = 1 ∧
    (∀ a' : Fin nA, 0 < M.π x₁ a' → M.P (x₁, a') x₂ = 1) ∧
    (∀ a'' : Fin nA, 0 < M.π x₂ a'' → M.P (x₂, a'') x₂ = 1)

lemma prob_eq_indicator_of_eq_one {m : ℕ} {p : Fin m → ℝ}
    (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) {x : Fin m} (hx : p x = 1) (y : Fin m) :
    p y = indicator x y := by
  unfold indicator
  split_ifs with hxy
  · subst hxy; exact hx
  · have hsum := Finset.add_sum_erase Finset.univ p (Finset.mem_univ x)
    rw [hp1, hx] at hsum
    have herase : ∑ z ∈ Finset.univ.erase x, p z = 0 := by linarith
    have hle : p y ≤ ∑ z ∈ Finset.univ.erase x, p z :=
      Finset.single_le_sum (fun z _ => hp0 z) (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩)
    exact le_antisymm (by linarith) (hp0 y)

lemma exists_pi_pos (M : TabularInstance nX nA) (x : Fin nX) :
    ∃ a : Fin nA, 0 < M.π x a := by
  by_contra h
  push_neg at h
  have h0 : ∑ a : Fin nA, M.π x a = 0 :=
    Finset.sum_eq_zero (fun a _ => le_antisymm (h a) (M.hπ_nonneg x a))
  linarith [M.hπ_sum x]

lemma exists_P_pos (M : TabularInstance nX nA) (r : Row nX nA) :
    ∃ y : Fin nX, 0 < M.P r y := by
  by_contra h
  push_neg at h
  have h0 : ∑ y : Fin nX, M.P r y = 0 :=
    Finset.sum_eq_zero (fun y _ => le_antisymm (h y) (M.hP_nonneg r y))
  linarith [M.hP_sum r]

lemma muStar_point_mass_implies_absorbing (M : TabularInstance nX nA)
    {r : Row nX nA} {y₀ : Fin nX} (h : muStar M r y₀ = 1) :
    M.P r y₀ = 1 ∧ (∀ a'' : Fin nA, 0 < M.π y₀ a'' → muStar M (y₀, a'') y₀ = 1) := by
  have hbell : (1 - M.γ) * M.P r y₀ + M.γ * ∑ r', Q M r r' * muStar M r' y₀ = 1 := by
    have := congrFun (congrFun (muStar_bellman M) r) y₀
    unfold bellmanOp at this
    linarith
  have hP1 : M.P r y₀ ≤ 1 := P_le_one M r y₀
  have hQ1 : ∑ r', Q M r r' * muStar M r' y₀ ≤ 1 := by
    calc ∑ r', Q M r r' * muStar M r' y₀
        ≤ ∑ r', Q M r r' * 1 := Finset.sum_le_sum (fun r' _ =>
          mul_le_mul_of_nonneg_left (muStar_le_one M r' y₀) (Q_nonneg M r r'))
      _ = 1 := by simp [Q_sum M r]
  have hP_eq : M.P r y₀ = 1 := by nlinarith [M.hγ_pos, M.hγ_lt]
  have hQ_eq : ∑ r', Q M r r' * muStar M r' y₀ = 1 := by nlinarith [M.hγ_pos, M.hγ_lt]
  refine ⟨hP_eq, fun a'' ha'' => ?_⟩
  have hdiff : ∑ r', Q M r r' * (1 - muStar M r' y₀) = 0 := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Q_sum M r]
    linarith
  have hle : Q M r (y₀, a'') * (1 - muStar M (y₀, a'') y₀) ≤
      ∑ r', Q M r r' * (1 - muStar M r' y₀) :=
    Finset.single_le_sum
      (fun r' _ => mul_nonneg (Q_nonneg M r r') (sub_nonneg.mpr (muStar_le_one M r' y₀)))
      (Finset.mem_univ (y₀, a''))
  have hQpos : 0 < Q M r (y₀, a'') := by unfold Q; rw [hP_eq, one_mul]; exact ha''
  have hnonneg : 0 ≤ Q M r (y₀, a'') * (1 - muStar M (y₀, a'') y₀) :=
    mul_nonneg hQpos.le (sub_nonneg.mpr (muStar_le_one M (y₀, a'') y₀))
  have h0 : Q M r (y₀, a'') * (1 - muStar M (y₀, a'') y₀) = 0 := le_antisymm (by linarith) hnonneg
  have hsub0 : 1 - muStar M (y₀, a'') y₀ = 0 := (mul_eq_zero.mp h0).resolve_left hQpos.ne'
  linarith

lemma backupVar_eq_zero_iff_pointwise (M : TabularInstance nX nA) (r : Row nX nA) :
    (∀ v : Fin nX → ℝ, backupVar M (muStar M) r v = 0) ↔
      (∀ (r' : Row nX nA) (y : Fin nX), 0 < Q M r r' → 0 < muStar M r' y →
        ∀ z : Fin nX, (1 - M.γ) * indicator r'.1 z + M.γ * indicator y z = muStar M r z) := by
  have hbell : ∀ z, bellmanOp M (muStar M) r z = muStar M r z := fun z =>
    congrFun (congrFun (muStar_bellman M) r) z
  constructor
  · intro hall r' y hQ hmu z
    have h0 := hall (indicator z)
    unfold backupVar at h0
    have hterm_nonneg : ∀ o : RowOutcome nX nA,
        0 ≤ Q M r o.1 * muStar M o.1 o.2 *
          ((1 - M.γ) * indicator z o.1.1 + M.γ * indicator z o.2 -
            ∑ w : Fin nX, bellmanOp M (muStar M) r w * indicator z w) ^ 2 := fun o =>
      mul_nonneg (mul_nonneg (Q_nonneg M r o.1) (muStar_nonneg M o.1 o.2)) (sq_nonneg _)
    have hle := Finset.single_le_sum (fun o _ => hterm_nonneg o) (Finset.mem_univ (r', y))
    have hprod0 : Q M r r' * muStar M r' y *
        ((1 - M.γ) * indicator z r'.1 + M.γ * indicator z y -
          ∑ w : Fin nX, bellmanOp M (muStar M) r w * indicator z w) ^ 2 = 0 :=
      le_antisymm (by linarith) (hterm_nonneg (r', y))
    have hsq0 : ((1 - M.γ) * indicator z r'.1 + M.γ * indicator z y -
        ∑ w : Fin nX, bellmanOp M (muStar M) r w * indicator z w) ^ 2 = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left (mul_pos hQ hmu).ne'
    have hlin := pow_eq_zero hsq0
    have hsum_ind : ∑ w : Fin nX, bellmanOp M (muStar M) r w * indicator z w = muStar M r z := by
      simp_rw [hbell]
      simp [indicator]
    have hsym1 : indicator z r'.1 = indicator r'.1 z := by
      unfold indicator; by_cases h : z = r'.1 <;> simp [h, Ne.symm]
    have hsym2 : indicator z y = indicator y z := by
      unfold indicator; by_cases h : z = y <;> simp [h, Ne.symm]
    rw [hsum_ind, hsym1, hsym2] at hlin
    linarith
  · intro hpt v
    unfold backupVar
    refine Finset.sum_eq_zero (fun o _ => ?_)
    rcases eq_or_lt_of_le (Q_nonneg M r o.1) with hQ0 | hQpos
    · rw [← hQ0]; simp
    · rcases eq_or_lt_of_le (muStar_nonneg M o.1 o.2) with hmu0 | hmupos
      · rw [← hmu0]; simp
      · have hmean : ∑ z : Fin nX, bellmanOp M (muStar M) r z * v z =
            (1 - M.γ) * v o.1.1 + M.γ * v o.2 := by
          simp_rw [hbell, ← hpt o.1 o.2 hQpos hmupos]
          simp_rw [add_mul, mul_assoc]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          simp [indicator]
        rw [hmean, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero]

lemma backupVar_zero_iff_DetOneStep (M : TabularInstance nX nA) (r : Row nX nA) :
    (∀ v : Fin nX → ℝ, backupVar M (muStar M) r v = 0) ↔ DetOneStepToAbsorbing M r := by
  rw [backupVar_eq_zero_iff_pointwise]
  constructor
  · intro hpt
    -- For every x' with P r x' > 0, there is a unique absorbing y(x') with muStar (x', a') y(x') = 1
    have hstep : ∀ x' : Fin nX, 0 < M.P r x' →
        ∃ y₀ : Fin nX,
          (∀ a' : Fin nA, 0 < M.π x' a' → muStar M (x', a') y₀ = 1) ∧
          (∀ z : Fin nX, (1 - M.γ) * indicator x' z + M.γ * indicator y₀ z = muStar M r z) ∧
          (∀ a'' : Fin nA, 0 < M.π y₀ a'' → muStar M (y₀, a'') y₀ = 1) := by
      intro x' hx'
      rcases exists_pi_pos M x' with ⟨a₀, ha₀⟩
      rcases suppSet_nonempty M (x', a₀) with ⟨y₀, hy₀⟩
      rw [mem_suppSet_iff] at hy₀
      have hQ0 : 0 < Q M r (x', a₀) := mul_pos hx' ha₀
      have hvec : ∀ z, (1 - M.γ) * indicator x' z + M.γ * indicator y₀ z = muStar M r z :=
        hpt (x', a₀) y₀ hQ0 hy₀
      have huniq : ∀ a' : Fin nA, 0 < M.π x' a' → muStar M (x', a') y₀ = 1 := by
        intro a' ha'
        have hQa' : 0 < Q M r (x', a') := mul_pos hx' ha'
        have hall0 : ∀ y : Fin nX, y ≠ y₀ → muStar M (x', a') y = 0 := by
          intro y hne
          by_contra hne0
          have hypos : 0 < muStar M (x', a') y :=
            lt_of_le_of_ne (muStar_nonneg M (x', a') y) (Ne.symm hne0)
          have heq1 := hpt (x', a') y hQa' hypos y
          have heq2 := hvec y
          have hind1 : indicator y y = 1 := by simp [indicator]
          have hind2 : indicator y₀ y = 0 := by simp [indicator, hne.symm]
          rw [hind1, mul_one] at heq1
          rw [hind2, mul_zero, add_zero] at heq2
          dsimp only at heq1
          linarith [M.hγ_pos]
        have hsum := muStar_sum M (x', a')
        rw [← Finset.add_sum_erase Finset.univ (muStar M (x', a')) (Finset.mem_univ y₀)] at hsum
        have herase : ∑ y ∈ Finset.univ.erase y₀, muStar M (x', a') y = 0 :=
          Finset.sum_eq_zero (fun y hy => hall0 y (Finset.ne_of_mem_erase hy))
        linarith
      have habs := (muStar_point_mass_implies_absorbing M (huniq a₀ ha₀)).2
      exact ⟨y₀, huniq, hvec, habs⟩
    -- Prove P(·|r) is a point mass at some x₁
    rcases exists_P_pos M r with ⟨x₁, hx₁⟩
    rcases hstep x₁ hx₁ with ⟨x₂, hx₂_mu, hx₂_vec, hx₂_abs⟩
    have hP_uniq : ∀ x' : Fin nX, x' ≠ x₁ → M.P r x' = 0 := by
      intro x' hne
      by_contra hne0
      have hx'pos : 0 < M.P r x' := lt_of_le_of_ne (M.hP_nonneg r x') (Ne.symm hne0)
      rcases hstep x' hx'pos with ⟨y', hy'_mu, hy'_vec, hy'_abs⟩
      -- Evaluate at x₁: (1-γ) + γ 1_{x₂ = x₁} = γ 1_{y' = x₁} -> y' = x₁
      have heval1 : (1 - M.γ) * indicator x₁ x₁ + M.γ * indicator x₂ x₁ =
          (1 - M.γ) * indicator x' x₁ + M.γ * indicator y' x₁ := by
        rw [hx₂_vec x₁, hy'_vec x₁]
      have hy'_eq : y' = x₁ := by
        by_contra hy'ne
        have h1 : indicator x₁ x₁ = 1 := by simp [indicator]
        have h2 : indicator x' x₁ = 0 := by simp [indicator, hne]
        have h3 : indicator y' x₁ = 0 := by simp [indicator, hy'ne]
        have h4 : 0 ≤ indicator x₂ x₁ := by unfold indicator; split_ifs <;> norm_num
        rw [h1, h2, h3] at heval1
        nlinarith [M.hγ_pos, M.hγ_lt]
      -- Evaluate at x': (1-γ) + γ 1_{y' = x'} = γ 1_{x₂ = x'} -> x₂ = x'
      have heval2 : (1 - M.γ) * indicator x₁ x' + M.γ * indicator x₂ x' =
          (1 - M.γ) * indicator x' x' + M.γ * indicator y' x' := by
        rw [hx₂_vec x', hy'_vec x']
      have hx₂_eq : x₂ = x' := by
        by_contra hx₂ne
        have h1 : indicator x' x' = 1 := by simp [indicator]
        have h2 : indicator x₁ x' = 0 := by simp [indicator, hne.symm]
        have h3 : indicator x₂ x' = 0 := by simp [indicator, hx₂ne]
        have h4 : 0 ≤ indicator y' x' := by unfold indicator; split_ifs <;> norm_num
        rw [h1, h2, h3] at heval2
        nlinarith [M.hγ_pos, M.hγ_lt]
      -- Now x₁ = y' is absorbing, so muStar (x₁, a₀) x₁ = 1 AND muStar (x₁, a₀) x₂ = 1, forcing x₂ = x₁
      rcases exists_pi_pos M x₁ with ⟨a₀, ha₀⟩
      have hmu_x₁ : muStar M (x₁, a₀) x₁ = 1 := by
        subst hy'_eq; exact hy'_abs a₀ ha₀
      have hmu_x₂ : muStar M (x₁, a₀) x₂ = 1 := hx₂_mu a₀ ha₀
      have hsum := muStar_sum M (x₁, a₀)
      have hx₂_ne_x₁ : x₂ ≠ x₁ := by rw [hx₂_eq]; exact hne
      have h2le : muStar M (x₁, a₀) x₁ + muStar M (x₁, a₀) x₂ ≤ ∑ y : Fin nX, muStar M (x₁, a₀) y := by
        have hpair : ({x₁, x₂} : Finset (Fin nX)) ⊆ Finset.univ := Finset.subset_univ _
        calc muStar M (x₁, a₀) x₁ + muStar M (x₁, a₀) x₂
            = ∑ y ∈ ({x₁, x₂} : Finset (Fin nX)), muStar M (x₁, a₀) y := by
                rw [Finset.sum_pair hx₂_ne_x₁.symm]
          _ ≤ ∑ y : Fin nX, muStar M (x₁, a₀) y :=
                Finset.sum_le_sum_of_subset_of_nonneg hpair (fun y _ _ => muStar_nonneg M (x₁, a₀) y)
      linarith
    have hPx₁ : M.P r x₁ = 1 := by
      have hsum := M.hP_sum r
      rw [← Finset.add_sum_erase Finset.univ (M.P r) (Finset.mem_univ x₁)] at hsum
      have herase : ∑ x' ∈ Finset.univ.erase x₁, M.P r x' = 0 :=
        Finset.sum_eq_zero (fun x' hx' => hP_uniq x' (Finset.ne_of_mem_erase hx'))
      linarith
    refine ⟨x₁, x₂, hPx₁, ?_, ?_⟩
    · intro a' ha'
      exact (muStar_point_mass_implies_absorbing M (hx₂_mu a' ha')).1
    · intro a'' ha''
      exact (muStar_point_mass_implies_absorbing M (hx₂_abs a'' ha'')).1
  · rintro ⟨x₁, x₂, hPx₁, hPx₁_to_x₂, hPx₂_abs⟩
    -- Prove Pstep t (x₂, a'') = e_{x₂}, Pstep t (x₁, a') = e_{x₂}, hence muStar (x₁, a') = e_{x₂}
    have hPstep_x₂ : ∀ t, ∀ a'' : Fin nA, 0 < M.π x₂ a'' →
        ∀ z, Pstep M t (x₂, a'') z = indicator x₂ z := by
      intro t
      induction t with
      | zero =>
          intro a'' ha'' z
          exact prob_eq_indicator_of_eq_one (M.hP_nonneg (x₂, a'')) (M.hP_sum (x₂, a''))
            (hPx₂_abs a'' ha'') z
      | succ t ih =>
          intro a'' ha'' z
          change ∑ r', Q M (x₂, a'') r' * Pstep M t r' z = indicator x₂ z
          have hPeq := prob_eq_indicator_of_eq_one (M.hP_nonneg (x₂, a'')) (M.hP_sum (x₂, a''))
            (hPx₂_abs a'' ha'')
          rw [Fintype.sum_prod_type]
          have hrow : ∀ x' : Fin nX,
              ∑ b' : Fin nA, Q M (x₂, a'') (x', b') * Pstep M t (x', b') z =
                indicator x₂ x' * indicator x₂ z := by
            intro x'
            by_cases hx : x' = x₂
            · subst hx
              have h1 : indicator x' x' = 1 := by simp [indicator]
              rw [h1, one_mul]
              have hsum_pi : ∑ b' : Fin nA, M.π x' b' * Pstep M t (x', b') z =
                  ∑ b' : Fin nA, M.π x' b' * indicator x' z := by
                refine Finset.sum_congr rfl (fun b' _ => ?_)
                rcases eq_or_lt_of_le (M.hπ_nonneg x' b') with h0 | hpos
                · rw [← h0]; simp
                · rw [ih b' hpos z]
              calc ∑ b' : Fin nA, Q M (x', a'') (x', b') * Pstep M t (x', b') z
                  = ∑ b' : Fin nA, M.π x' b' * Pstep M t (x', b') z := by
                      refine Finset.sum_congr rfl (fun b' _ => ?_)
                      unfold Q; rw [hPx₂_abs a'' ha'', one_mul]
                _ = ∑ b' : Fin nA, M.π x' b' * indicator x' z := hsum_pi
                _ = indicator x' z := by rw [← Finset.sum_mul, M.hπ_sum x', one_mul]
            · have hP0 : M.P (x₂, a'') x' = 0 := by rw [hPeq x']; simp [indicator, Ne.symm hx]
              have hind0 : indicator x₂ x' = 0 := by simp [indicator, Ne.symm hx]
              rw [hind0, zero_mul]
              refine Finset.sum_eq_zero (fun b' _ => ?_)
              unfold Q; rw [hP0]; simp
          simp_rw [hrow]
          simp [indicator]
    have hPstep_x₁ : ∀ t, ∀ a' : Fin nA, 0 < M.π x₁ a' →
        ∀ z, Pstep M t (x₁, a') z = indicator x₂ z := by
      intro t a' ha' z
      cases t with
      | zero =>
          exact prob_eq_indicator_of_eq_one (M.hP_nonneg (x₁, a')) (M.hP_sum (x₁, a'))
            (hPx₁_to_x₂ a' ha') z
      | succ t =>
          change ∑ r', Q M (x₁, a') r' * Pstep M t r' z = indicator x₂ z
          have hPeq := prob_eq_indicator_of_eq_one (M.hP_nonneg (x₁, a')) (M.hP_sum (x₁, a'))
            (hPx₁_to_x₂ a' ha')
          rw [Fintype.sum_prod_type]
          have hrow : ∀ x' : Fin nX,
              ∑ b' : Fin nA, Q M (x₁, a') (x', b') * Pstep M t (x', b') z =
                indicator x₂ x' * indicator x₂ z := by
            intro x'
            by_cases hx : x' = x₂
            · subst hx
              have h1 : indicator x' x' = 1 := by simp [indicator]
              rw [h1, one_mul]
              have hsum_pi : ∑ b' : Fin nA, M.π x' b' * Pstep M t (x', b') z =
                  ∑ b' : Fin nA, M.π x' b' * indicator x' z := by
                refine Finset.sum_congr rfl (fun b' _ => ?_)
                rcases eq_or_lt_of_le (M.hπ_nonneg x' b') with h0 | hpos
                · rw [← h0]; simp
                · rw [hPstep_x₂ t b' hpos z]
              calc ∑ b' : Fin nA, Q M (x₁, a') (x', b') * Pstep M t (x', b') z
                  = ∑ b' : Fin nA, M.π x' b' * Pstep M t (x', b') z := by
                      refine Finset.sum_congr rfl (fun b' _ => ?_)
                      unfold Q; rw [hPx₁_to_x₂ a' ha', one_mul]
                _ = ∑ b' : Fin nA, M.π x' b' * indicator x' z := hsum_pi
                _ = indicator x' z := by rw [← Finset.sum_mul, M.hπ_sum x', one_mul]
            · have hP0 : M.P (x₁, a') x' = 0 := by rw [hPeq x']; simp [indicator, Ne.symm hx]
              have hind0 : indicator x₂ x' = 0 := by simp [indicator, Ne.symm hx]
              rw [hind0, zero_mul]
              refine Finset.sum_eq_zero (fun b' _ => ?_)
              unfold Q; rw [hP0]; simp
          simp_rw [hrow]
          simp [indicator]
    have hmu_x₁ : ∀ a' : Fin nA, 0 < M.π x₁ a' → ∀ z, muStar M (x₁, a') z = indicator x₂ z := by
      intro a' ha' z
      have hsum : HasSum (fun t => geomMass M t * indicator x₂ z) (indicator x₂ z) := by
        simpa using (geomMass_hasSum M).mul_right (indicator x₂ z)
      have heq : (fun t => geomMass M t * Pstep M t (x₁, a') z) =
          (fun t => geomMass M t * indicator x₂ z) := by
        funext t; rw [hPstep_x₁ t a' ha' z]
      have hmu := muStar_hasSum M (x₁, a') z
      rw [heq] at hmu
      exact hmu.unique hsum
    have hPeq_r := prob_eq_indicator_of_eq_one (M.hP_nonneg r) (M.hP_sum r) hPx₁
    have hmu_r : ∀ z, muStar M r z = (1 - M.γ) * indicator x₁ z + M.γ * indicator x₂ z := by
      intro z
      have hbell := congrFun (congrFun (muStar_bellman M) r) z
      rw [← hbell]
      unfold bellmanOp
      rw [hPeq_r z]
      congr 1
      congr 1
      rw [Fintype.sum_prod_type]
      have hrow : ∀ x' : Fin nX,
          ∑ a' : Fin nA, Q M r (x', a') * muStar M (x', a') z = indicator x₁ x' * indicator x₂ z := by
        intro x'
        by_cases hx : x' = x₁
        · subst hx
          have h1 : indicator x' x' = 1 := by simp [indicator]
          rw [h1, one_mul]
          calc ∑ a' : Fin nA, Q M r (x', a') * muStar M (x', a') z
              = ∑ a' : Fin nA, M.π x' a' * muStar M (x', a') z := by
                  refine Finset.sum_congr rfl (fun a' _ => ?_)
                  unfold Q; rw [hPx₁, one_mul]
            _ = ∑ a' : Fin nA, M.π x' a' * indicator x₂ z := by
                  refine Finset.sum_congr rfl (fun a' _ => ?_)
                  rcases eq_or_lt_of_le (M.hπ_nonneg x' a') with h0 | hpos
                  · rw [← h0]; simp
                  · rw [hmu_x₁ a' hpos z]
            _ = indicator x₂ z := by rw [← Finset.sum_mul, M.hπ_sum x', one_mul]
        · have hP0 : M.P r x' = 0 := by rw [hPeq_r x']; simp [indicator, Ne.symm hx]
          have hind0 : indicator x₁ x' = 0 := by simp [indicator, Ne.symm hx]
          rw [hind0, zero_mul]
          refine Finset.sum_eq_zero (fun a' _ => ?_)
          unfold Q; rw [hP0]; simp
      simp_rw [hrow]
      simp [indicator]
    intro r' y hQ hmu z
    have hr'1 : r'.1 = x₁ := by
      by_contra hne
      have hP0 : M.P r r'.1 = 0 := by rw [hPeq_r r'.1]; simp [indicator, Ne.symm hne]
      unfold Q at hQ; rw [hP0, zero_mul] at hQ; exact lt_irrefl 0 hQ
    have hπ_pos : 0 < M.π x₁ r'.2 := by
      unfold Q at hQ; rw [hr'1, hPx₁, one_mul] at hQ; exact hQ
    have hy_eq : y = x₂ := by
      by_contra hne
      have hmu0 : muStar M r' y = 0 := by
        have hr'_eq : r' = (x₁, r'.2) := Prod.ext hr'1 rfl
        rw [hr'_eq, hmu_x₁ r'.2 hπ_pos y]
        simp [indicator, Ne.symm hne]
      linarith
    rw [hr'1, hy_eq, hmu_r z]

lemma not_HasBackupVariance_iff (M : TabularInstance nX nA) :
    ¬ HasBackupVariance M ↔ ∀ r : Row nX nA, DetOneStepToAbsorbing M r := by
  unfold HasBackupVariance
  push_neg
  exact forall_congr' (fun r => backupVar_zero_iff_DetOneStep M r)

lemma HasBackupVariance_gamma_indep (M₁ M₂ : TabularInstance nX nA)
    (hP : M₁.P = M₂.P) (hπ : M₁.π = M₂.π) :
    HasBackupVariance M₁ ↔ HasBackupVariance M₂ := by
  rw [← not_iff_not, not_HasBackupVariance_iff, not_HasBackupVariance_iff]
  unfold DetOneStepToAbsorbing
  rw [hP, hπ]

lemma not_Z_and_not_V_iff_card_one (M : TabularInstance nX nA) :
    (¬ HasZeroTarget M ∧ ¬ HasBackupVariance M) ↔ nX = 1 := by
  constructor
  · rintro ⟨hnoZ, hnoV⟩
    rw [not_HasBackupVariance_iff] at hnoV
    by_contra hne1
    have hnX0 := M.hnX
    have hnX2 : 2 ≤ nX := by omega
    let r₀ : Row nX nA := ⟨⟨0, M.hnX⟩, ⟨0, M.hnA⟩⟩
    rcases hnoV r₀ with ⟨x₁, x₂, _, hPx₁, hPx₂⟩
    rcases exists_pi_pos M x₁ with ⟨a₀, ha₀⟩
    -- Pick a state z ≠ x₂
    have hex_ne : ∃ z : Fin nX, z ≠ x₂ := by
      by_cases h0 : (⟨0, M.hnX⟩ : Fin nX) = x₂
      · refine ⟨⟨1, by omega⟩, ?_⟩
        intro heq; rw [← h0] at heq; exact absurd (congrArg Fin.val heq) (by norm_num)
      · exact ⟨⟨0, M.hnX⟩, h0⟩
    rcases hex_ne with ⟨z, hz⟩
    -- Show muStar (x₁, a₀) z = 0 using DetOneStepToAbsorbing at (x₁, a₀)
    have hPstep0 : ∀ t, Pstep M t (x₁, a₀) z = 0 := by
      have hPstep_x₂ : ∀ t, ∀ a'' : Fin nA, 0 < M.π x₂ a'' → Pstep M t (x₂, a'') z = 0 := by
        intro t
        induction t with
        | zero =>
            intro a'' ha''
            change M.P (x₂, a'') z = 0
            have := prob_eq_indicator_of_eq_one (M.hP_nonneg (x₂, a'')) (M.hP_sum (x₂, a''))
              (hPx₂ a'' ha'') z
            rw [this]; simp [indicator, hz.symm]
        | succ t ih =>
            intro a'' ha''
            change ∑ r', Q M (x₂, a'') r' * Pstep M t r' z = 0
            refine Finset.sum_eq_zero (fun r' _ => ?_)
            by_cases hx : r'.1 = x₂
            · rcases eq_or_lt_of_le (M.hπ_nonneg r'.1 r'.2) with h0 | hpos
              · unfold Q; rw [← h0]; simp
              · have hr'_eq : r' = (x₂, r'.2) := Prod.ext hx rfl
                rw [hr'_eq, ih r'.2 (by rwa [← hx])]; simp
            · have hP0 : M.P (x₂, a'') r'.1 = 0 := by
                have := prob_eq_indicator_of_eq_one (M.hP_nonneg (x₂, a'')) (M.hP_sum (x₂, a''))
                  (hPx₂ a'' ha'') r'.1
                rw [this]; simp [indicator, Ne.symm hx]
              unfold Q; rw [hP0]; simp
      intro t
      cases t with
      | zero =>
          change M.P (x₁, a₀) z = 0
          have := prob_eq_indicator_of_eq_one (M.hP_nonneg (x₁, a₀)) (M.hP_sum (x₁, a₀))
            (hPx₁ a₀ ha₀) z
          rw [this]; simp [indicator, hz.symm]
      | succ t =>
          change ∑ r', Q M (x₁, a₀) r' * Pstep M t r' z = 0
          refine Finset.sum_eq_zero (fun r' _ => ?_)
          by_cases hx : r'.1 = x₂
          · rcases eq_or_lt_of_le (M.hπ_nonneg r'.1 r'.2) with h0 | hpos
            · unfold Q; rw [← h0]; simp
            · have hr'_eq : r' = (x₂, r'.2) := Prod.ext hx rfl
              rw [hr'_eq, hPstep_x₂ t r'.2 (by rwa [← hx])]; simp
          · have hP0 : M.P (x₁, a₀) r'.1 = 0 := by
              have := prob_eq_indicator_of_eq_one (M.hP_nonneg (x₁, a₀)) (M.hP_sum (x₁, a₀))
                (hPx₁ a₀ ha₀) r'.1
              rw [this]; simp [indicator, Ne.symm hx]
            unfold Q; rw [hP0]; simp
    exact hnoZ ((HasZeroTarget_iff_unreachable M).mpr ⟨(x₁, a₀), z, hPstep0⟩)
  · intro hnX1
    subst hnX1
    have huniq : ∀ y : Fin 1, y = ⟨0, by norm_num⟩ := fun y => Fin.ext (Nat.lt_one_iff.mp y.isLt)
    constructor
    · intro ⟨r, z, hz⟩
      have hsum := muStar_sum M r
      have h1 : ∑ y : Fin 1, muStar M r y = muStar M r z := by
        rw [Finset.sum_eq_single z]
        · intro y _ hy; exact absurd (by rw [huniq y, huniq z]) hy
        · intro h; exact absurd (Finset.mem_univ z) h
      linarith
    · rw [not_HasBackupVariance_iff]
      intro r
      refine ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ?_, ?_, ?_⟩
      · have hsum := M.hP_sum r
        have h1 : ∑ y : Fin 1, M.P r y = M.P r ⟨0, by norm_num⟩ := by
          rw [Finset.sum_eq_single ⟨0, by norm_num⟩]
          · intro y _ hy; exact absurd (huniq y) hy
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith
      · intro a' _
        have hsum := M.hP_sum (⟨0, by norm_num⟩, a')
        have h1 : ∑ y : Fin 1, M.P (⟨0, by norm_num⟩, a') y =
            M.P (⟨0, by norm_num⟩, a') ⟨0, by norm_num⟩ := by
          rw [Finset.sum_eq_single ⟨0, by norm_num⟩]
          · intro y _ hy; exact absurd (huniq y) hy
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith
      · intro a'' _
        have hsum := M.hP_sum (⟨0, by norm_num⟩, a'')
        have h1 : ∑ y : Fin 1, M.P (⟨0, by norm_num⟩, a'') y =
            M.P (⟨0, by norm_num⟩, a'') ⟨0, by norm_num⟩ := by
          rw [Finset.sum_eq_single ⟨0, by norm_num⟩]
          · intro y _ hy; exact absurd (huniq y) hy
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith

-- Lemma 2: Neumann row weights w, support-monotone weights tw, and weighted CS contraction

def QrowSum (M : TabularInstance nX nA) : ℕ → Row nX nA → ℝ
  | 0, _ => 1
  | t + 1, r' => ∑ r : Row nX nA, QrowSum M t r * Q M r r'

lemma QrowSum_nonneg (M : TabularInstance nX nA) : ∀ t r, 0 ≤ QrowSum M t r
  | 0, _ => by simp [QrowSum]
  | t + 1, r' => Finset.sum_nonneg (fun r _ => mul_nonneg (QrowSum_nonneg M t r) (Q_nonneg M r r'))

lemma QrowSum_sum (M : TabularInstance nX nA) :
    ∀ t, ∑ r : Row nX nA, QrowSum M t r = (Fintype.card (Row nX nA) : ℝ)
  | 0 => by simp [QrowSum]
  | t + 1 => by
      change ∑ r' : Row nX nA, ∑ r : Row nX nA, QrowSum M t r * Q M r r' = _
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, Q_sum M, mul_one]
      exact QrowSum_sum M t

lemma QrowSum_le_card (M : TabularInstance nX nA) (t : ℕ) (r : Row nX nA) :
    QrowSum M t r ≤ (Fintype.card (Row nX nA) : ℝ) := by
  rw [← QrowSum_sum M t]
  exact Finset.single_le_sum (fun r' _ => QrowSum_nonneg M t r') (Finset.mem_univ r)

def rowWeight (M : TabularInstance nX nA) (r : Row nX nA) : ℝ :=
  ∑' t : ℕ, (Real.sqrt M.γ) ^ t * QrowSum M t r

def totalWeight (M : TabularInstance nX nA) : ℝ :=
  ∑ r : Row nX nA, rowWeight M r

def suppWeight (M : TabularInstance nX nA) (r : Row nX nA) : ℝ :=
  rowWeight M r / (suppCard M r : ℝ)

def qGamma (M : TabularInstance nX nA) : ℝ :=
  Real.sqrt (Real.sqrt M.γ)

lemma sqrt_gamma_pos (M : TabularInstance nX nA) : 0 < Real.sqrt M.γ :=
  Real.sqrt_pos.mpr M.hγ_pos

lemma sqrt_gamma_lt_one (M : TabularInstance nX nA) : Real.sqrt M.γ < 1 := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
  simpa using M.hγ_lt

lemma qGamma_pos (M : TabularInstance nX nA) : 0 < qGamma M :=
  Real.sqrt_pos.mpr (sqrt_gamma_pos M)

lemma qGamma_lt_one (M : TabularInstance nX nA) : qGamma M < 1 := by
  unfold qGamma
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
  simpa using sqrt_gamma_lt_one M

lemma qGamma_sq (M : TabularInstance nX nA) : (qGamma M) ^ 2 = Real.sqrt M.γ :=
  Real.sq_sqrt (sqrt_gamma_pos M).le

lemma qGamma_pow_four (M : TabularInstance nX nA) : (qGamma M) ^ 4 = M.γ := by
  have h1 : (qGamma M) ^ 4 = ((qGamma M) ^ 2) ^ 2 := by ring
  rw [h1, qGamma_sq M, Real.sq_sqrt M.hγ_pos.le]

lemma one_sub_qGamma_cube_pos (M : TabularInstance nX nA) : 0 < 1 - (qGamma M) ^ 3 := by
  have h1 : (qGamma M) ^ 3 < 1 := by
    have hlt := qGamma_lt_one M
    have hpos := qGamma_pos M
    nlinarith [sq_nonneg (qGamma M)]
  linarith

lemma rowWeight_summable (M : TabularInstance nX nA) (r : Row nX nA) :
    Summable (fun t => (Real.sqrt M.γ) ^ t * QrowSum M t r) := by
  have hgeom := (hasSum_geometric_of_lt_one (sqrt_gamma_pos M).le (sqrt_gamma_lt_one M)).summable
  exact Summable.of_nonneg_of_le
    (fun t => mul_nonneg (pow_nonneg (sqrt_gamma_pos M).le t) (QrowSum_nonneg M t r))
    (fun t => mul_le_mul_of_nonneg_left (QrowSum_le_card M t r) (pow_nonneg (sqrt_gamma_pos M).le t))
    (hgeom.mul_right (Fintype.card (Row nX nA) : ℝ))

lemma rowWeight_hasSum (M : TabularInstance nX nA) (r : Row nX nA) :
    HasSum (fun t => (Real.sqrt M.γ) ^ t * QrowSum M t r) (rowWeight M r) :=
  (rowWeight_summable M r).hasSum

lemma rowWeight_ge_one (M : TabularInstance nX nA) (r : Row nX nA) :
    1 ≤ rowWeight M r := by
  have h0 : (Real.sqrt M.γ) ^ 0 * QrowSum M 0 r ≤ rowWeight M r :=
    (rowWeight_summable M r).le_tsum 0
      (fun t _ => mul_nonneg (pow_nonneg (sqrt_gamma_pos M).le t) (QrowSum_nonneg M t r))
  simpa [QrowSum] using h0

lemma rowWeight_pos (M : TabularInstance nX nA) (r : Row nX nA) :
    0 < rowWeight M r :=
  lt_of_lt_of_le zero_lt_one (rowWeight_ge_one M r)

lemma totalWeight_eq (M : TabularInstance nX nA) :
    totalWeight M = (Fintype.card (Row nX nA) : ℝ) / (1 - Real.sqrt M.γ) := by
  have hsum : HasSum (fun t => ∑ r : Row nX nA, (Real.sqrt M.γ) ^ t * QrowSum M t r)
      (totalWeight M) :=
    hasSum_sum (fun r _ => rowWeight_hasSum M r)
  have hEq : (fun t => ∑ r : Row nX nA, (Real.sqrt M.γ) ^ t * QrowSum M t r) =
      fun t => (Real.sqrt M.γ) ^ t * (Fintype.card (Row nX nA) : ℝ) := by
    funext t
    rw [← Finset.mul_sum, QrowSum_sum M t]
  rw [hEq] at hsum
  have hgeom := (hasSum_geometric_of_lt_one (sqrt_gamma_pos M).le
    (sqrt_gamma_lt_one M)).mul_right (Fintype.card (Row nX nA) : ℝ)
  have heq := hsum.unique hgeom
  rw [heq]; ring

lemma totalWeight_pos (M : TabularInstance nX nA) : 0 < totalWeight M := by
  rw [totalWeight_eq]
  have hcard : 0 < (Fintype.card (Row nX nA) : ℝ) := by
    have hN : 0 < nX * nA := Nat.mul_pos M.hnX M.hnA
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact_mod_cast hN
  exact div_pos hcard (sub_pos.mpr (sqrt_gamma_lt_one M))

lemma rowWeight_Q_eq (M : TabularInstance nX nA) (r' : Row nX nA) :
    ∑ r : Row nX nA, rowWeight M r * Q M r r' =
      (Real.sqrt M.γ)⁻¹ * (rowWeight M r' - 1) := by
  have h1 := rowWeight_hasSum M r'
  have htail := (hasSum_nat_add_iff' 1).mpr h1
  have hrhs : HasSum (fun t => (Real.sqrt M.γ) ^ (t + 1) * QrowSum M (t + 1) r')
      (Real.sqrt M.γ * ∑ r : Row nX nA, rowWeight M r * Q M r r') := by
    have hsum : HasSum (fun t => ∑ r : Row nX nA, ((Real.sqrt M.γ) ^ t * QrowSum M t r) * Q M r r')
        (∑ r : Row nX nA, rowWeight M r * Q M r r') :=
      hasSum_sum (fun r _ => (rowWeight_hasSum M r).mul_right (Q M r r'))
    convert hsum.mul_left (Real.sqrt M.γ) using 1
    funext t
    change (Real.sqrt M.γ) ^ (t + 1) * (∑ r, QrowSum M t r * Q M r r') = _
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [pow_succ]; ring
  have heq := htail.unique hrhs
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, QrowSum, mul_one] at heq
  have hsne : Real.sqrt M.γ ≠ 0 := (sqrt_gamma_pos M).ne'
  rw [eq_comm]
  calc (Real.sqrt M.γ)⁻¹ * (rowWeight M r' - 1)
      = (Real.sqrt M.γ)⁻¹ * (Real.sqrt M.γ * ∑ r, rowWeight M r * Q M r r') := by rw [heq]
    _ = ∑ r, rowWeight M r * Q M r r' := by field_simp [hsne]

lemma rowWeight_Q_le (M : TabularInstance nX nA) (r' : Row nX nA) :
    ∑ r : Row nX nA, rowWeight M r * Q M r r' ≤ (Real.sqrt M.γ)⁻¹ * rowWeight M r' := by
  rw [rowWeight_Q_eq]
  have hpos : 0 < (Real.sqrt M.γ)⁻¹ := inv_pos.mpr (sqrt_gamma_pos M)
  nlinarith

lemma suppWeight_pos (M : TabularInstance nX nA) (r : Row nX nA) :
    0 < suppWeight M r :=
  div_pos (rowWeight_pos M r) (Nat.cast_pos.mpr (suppCard_pos M r))

lemma suppWeight_Q_le (M : TabularInstance nX nA) (r' : Row nX nA) :
    ∑ r : Row nX nA, suppWeight M r * Q M r r' ≤ (Real.sqrt M.γ)⁻¹ * suppWeight M r' := by
  unfold suppWeight
  have hmr' : (0 : ℝ) < (suppCard M r' : ℝ) := Nat.cast_pos.mpr (suppCard_pos M r')
  calc ∑ r : Row nX nA, rowWeight M r / (suppCard M r : ℝ) * Q M r r'
      ≤ ∑ r : Row nX nA, rowWeight M r / (suppCard M r' : ℝ) * Q M r r' := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        rcases eq_or_lt_of_le (Q_nonneg M r r') with hQ0 | hQpos
        · rw [← hQ0]; simp
        · have hcard : (suppCard M r' : ℝ) ≤ (suppCard M r : ℝ) :=
            Nat.cast_le.mpr (suppCard_mono M hQpos)
          have hdiv : rowWeight M r / (suppCard M r : ℝ) ≤ rowWeight M r / (suppCard M r' : ℝ) :=
            div_le_div_of_nonneg_left (rowWeight_pos M r).le hmr' hcard
          exact mul_le_mul_of_nonneg_right hdiv hQpos.le
    _ = (∑ r : Row nX nA, rowWeight M r * Q M r r') / (suppCard M r' : ℝ) := by
        simp_rw [div_eq_mul_inv]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun r _ => by ring)
    _ ≤ ((Real.sqrt M.γ)⁻¹ * rowWeight M r') / (suppCard M r' : ℝ) :=
        div_le_div_of_nonneg_right (rowWeight_Q_le M r') hmr'.le
    _ = (Real.sqrt M.γ)⁻¹ * (rowWeight M r' / (suppCard M r' : ℝ)) := by ring

lemma weighted_cs_contraction {ι : Type*} (M : TabularInstance nX nA) (s : Finset ι)
    (ω : Row nX nA → ℝ) (hω0 : ∀ r, 0 ≤ ω r)
    (hωQ : ∀ r', ∑ r, ω r * Q M r r' ≤ (Real.sqrt M.γ)⁻¹ * ω r')
    (u : Row nX nA → ι → ℝ) :
    ∑ r : Row nX nA, ∑ r' : Row nX nA, ω r * Q M r r' * (∑ i ∈ s, u r i * u r' i) ≤
      (qGamma M)⁻¹ * ∑ r : Row nX nA, ω r * (∑ i ∈ s, (u r i) ^ 2) := by
  have hqpos : 0 < qGamma M := qGamma_pos M
  have hpoint : ∀ r r' : Row nX nA,
      ∑ i ∈ s, u r i * u r' i ≤
        (1 / 2) * ((qGamma M)⁻¹ * (∑ i ∈ s, (u r i) ^ 2) +
          qGamma M * (∑ i ∈ s, (u r' i) ^ 2)) := by
    intro r r'
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hsq : 0 ≤ (u r i / Real.sqrt (qGamma M) - u r' i * Real.sqrt (qGamma M)) ^ 2 :=
      sq_nonneg _
    have hsq_eq : (u r i / Real.sqrt (qGamma M) - u r' i * Real.sqrt (qGamma M)) ^ 2 =
        (qGamma M)⁻¹ * (u r i) ^ 2 + qGamma M * (u r' i) ^ 2 - 2 * (u r i * u r' i) := by
      have hspos : Real.sqrt (qGamma M) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
      have hsq2 : (Real.sqrt (qGamma M)) ^ 2 = qGamma M := Real.sq_sqrt hqpos.le
      rw [sub_sq, div_pow, mul_pow, hsq2]
      have hmid : 2 * (u r i / Real.sqrt (qGamma M)) * (u r' i * Real.sqrt (qGamma M)) =
          2 * (u r i * u r' i) := by field_simp [hspos]
      rw [hmid, div_eq_mul_inv]
      ring
    linarith
  calc ∑ r : Row nX nA, ∑ r' : Row nX nA, ω r * Q M r r' * (∑ i ∈ s, u r i * u r' i)
      ≤ ∑ r : Row nX nA, ∑ r' : Row nX nA, ω r * Q M r r' *
          ((1 / 2) * ((qGamma M)⁻¹ * (∑ i ∈ s, (u r i) ^ 2) +
            qGamma M * (∑ i ∈ s, (u r' i) ^ 2))) := by
        refine Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun r' _ => ?_))
        exact mul_le_mul_of_nonneg_left (hpoint r r') (mul_nonneg (hω0 r) (Q_nonneg M r r'))
    _ = (1 / 2) * (qGamma M)⁻¹ * (∑ r : Row nX nA, ω r * (∑ r', Q M r r') * (∑ i ∈ s, (u r i) ^ 2)) +
        (1 / 2) * qGamma M * (∑ r' : Row nX nA, (∑ r, ω r * Q M r r') * (∑ i ∈ s, (u r' i) ^ 2)) := by
        have hsplit : ∀ r r' : Row nX nA,
            ω r * Q M r r' *
              ((1 / 2) * ((qGamma M)⁻¹ * (∑ i ∈ s, (u r i) ^ 2) +
                qGamma M * (∑ i ∈ s, (u r' i) ^ 2))) =
            (1 / 2) * (qGamma M)⁻¹ * (ω r * Q M r r' * (∑ i ∈ s, (u r i) ^ 2)) +
            (1 / 2) * qGamma M * (ω r * Q M r r' * (∑ i ∈ s, (u r' i) ^ 2)) :=
          fun r r' => by ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        congr 1
        · simp_rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        · simp_rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun r' _ => ?_)
          rw [← Finset.sum_mul]
    _ ≤ (1 / 2) * (qGamma M)⁻¹ * (∑ r : Row nX nA, ω r * (∑ i ∈ s, (u r i) ^ 2)) +
        (1 / 2) * qGamma M * (∑ r' : Row nX nA, ((Real.sqrt M.γ)⁻¹ * ω r') * (∑ i ∈ s, (u r' i) ^ 2)) := by
        simp_rw [Q_sum M, mul_one]
        have h2 : ∑ r' : Row nX nA, (∑ r, ω r * Q M r r') * (∑ i ∈ s, (u r' i) ^ 2) ≤
            ∑ r' : Row nX nA, ((Real.sqrt M.γ)⁻¹ * ω r') * (∑ i ∈ s, (u r' i) ^ 2) :=
          Finset.sum_le_sum (fun r' _ =>
            mul_le_mul_of_nonneg_right (hωQ r') (Finset.sum_nonneg (fun i _ => sq_nonneg _)))
        have hfac : 0 ≤ (1 / 2) * qGamma M := by positivity
        linarith [mul_le_mul_of_nonneg_left h2 hfac]
    _ = (qGamma M)⁻¹ * ∑ r : Row nX nA, ω r * (∑ i ∈ s, (u r i) ^ 2) := by
        have hqeq : qGamma M * (Real.sqrt M.γ)⁻¹ = (qGamma M)⁻¹ := by
          rw [← qGamma_sq M]
          field_simp [hqpos.ne']
        have hpull : ∑ r' : Row nX nA, ((Real.sqrt M.γ)⁻¹ * ω r') * (∑ i ∈ s, (u r' i) ^ 2) =
            (Real.sqrt M.γ)⁻¹ * ∑ r' : Row nX nA, ω r' * (∑ i ∈ s, (u r' i) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r' _ => by ring)
        rw [hpull]
        calc (1 / 2) * (qGamma M)⁻¹ * (∑ r, ω r * ∑ i ∈ s, u r i ^ 2) +
              (1 / 2) * qGamma M * ((Real.sqrt M.γ)⁻¹ * ∑ r', ω r' * ∑ i ∈ s, u r' i ^ 2)
            = (1 / 2) * (qGamma M)⁻¹ * (∑ r, ω r * ∑ i ∈ s, u r i ^ 2) +
              (1 / 2) * (qGamma M * (Real.sqrt M.γ)⁻¹) * (∑ r, ω r * ∑ i ∈ s, u r i ^ 2) := by ring
          _ = (qGamma M)⁻¹ * ∑ r, ω r * ∑ i ∈ s, u r i ^ 2 := by rw [hqeq]; ring

-- Scalar specialization of Lemma 2 (for V_r in Proposition 3)
lemma weighted_cs_contraction_scalar (M : TabularInstance nX nA)
    (ω : Row nX nA → ℝ) (hω0 : ∀ r, 0 ≤ ω r)
    (hωQ : ∀ r', ∑ r, ω r * Q M r r' ≤ (Real.sqrt M.γ)⁻¹ * ω r')
    (u : Row nX nA → ℝ) :
    ∑ r : Row nX nA, ∑ r' : Row nX nA, ω r * Q M r r' * (u r * u r') ≤
      (qGamma M)⁻¹ * ∑ r : Row nX nA, ω r * (u r) ^ 2 := by
  have h := weighted_cs_contraction M (Finset.univ : Finset (Fin 1)) ω hω0 hωQ (fun r _ => u r)
  simpa using h

-- ============================================================================
-- Section 4: Global KL Lyapunov (Lemma 3), Shifted Logits (Lemma 4), & Prop 1
-- ============================================================================

def klRow (M : TabularInstance nX nA) (r : Row nX nA) (v : Fin nX → ℝ) : ℝ :=
  ∑ y ∈ suppSet M r, muStar M r y * Real.log (muStar M r y / softmax v y)

def LGlobal (M : TabularInstance nX nA) (φ : Logits nX nA) : ℝ :=
  ∑ r : Row nX nA, rowWeight M r * klRow M r (φ r)

lemma klRow_eq_full_sum (M : TabularInstance nX nA) (r : Row nX nA) (v : Fin nX → ℝ) :
    klRow M r v =
      ∑ y : Fin nX, if 0 < muStar M r y then muStar M r y * Real.log (muStar M r y / softmax v y) else 0 := by
  unfold klRow suppSet
  classical
  rw [Finset.sum_filter]

lemma pinsker_klRow (M : TabularInstance nX nA) (r : Row nX nA) (v : Fin nX → ℝ) :
    (rowL1 (muStar M r) (softmax v)) ^ 2 ≤ 2 * klRow M r v := by
  rw [klRow_eq_full_sum]
  exact pinsker_finset Finset.univ (muStar M r) (softmax v)
    (fun y _ => muStar_nonneg M r y) (muStar_sum M r)
    (fun y _ => softmax_pos M.hnX v y) (softmax_sum M.hnX v)

lemma klRow_nonneg (M : TabularInstance nX nA) (r : Row nX nA) (v : Fin nX → ℝ) :
    0 ≤ klRow M r v := by
  have h := pinsker_klRow M r v
  nlinarith [sq_nonneg (rowL1 (muStar M r) (softmax v))]

lemma LGlobal_nonneg (M : TabularInstance nX nA) (φ : Logits nX nA) :
    0 ≤ LGlobal M φ :=
  Finset.sum_nonneg (fun r _ => mul_nonneg (rowWeight_pos M r).le (klRow_nonneg M r (φ r)))

lemma sum_suppSet_muStar (M : TabularInstance nX nA) (r : Row nX nA) :
    ∑ y ∈ suppSet M r, muStar M r y = 1 := by
  rw [← muStar_sum M r]
  unfold suppSet
  classical
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  split_ifs with hpos
  · rfl
  · exact le_antisymm (muStar_nonneg M r y) (not_lt.mp hpos)

lemma klRow_smooth (M : TabularInstance nX nA) (r : Row nX nA) (v Δ : Fin nX → ℝ) :
    klRow M r (fun y => v y + Δ y) - klRow M r v ≤
      (∑ y : Fin nX, (softmax v y - muStar M r y) * Δ y) + (1 / 2) * ∑ y : Fin nX, (Δ y) ^ 2 := by
  set Z0 := ∑ z : Fin nX, Real.exp (v z)
  set Z1 := ∑ z : Fin nX, Real.exp (v z + Δ z)
  have hZ0 : 0 < Z0 := softmax_denom_pos M.hnX v
  have hZ1 : 0 < Z1 := softmax_denom_pos M.hnX (fun z => v z + Δ z)
  have hratio : Z1 / Z0 = ∑ y : Fin nX, softmax v y * Real.exp (Δ y) := by
    dsimp only [Z1, Z0]
    unfold softmax
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Real.exp_add]
    ring
  have hdiff : klRow M r (fun y => v y + Δ y) - klRow M r v =
      -(∑ y ∈ suppSet M r, muStar M r y * Δ y) + Real.log (Z1 / Z0) := by
    unfold klRow
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ y ∈ suppSet M r,
        muStar M r y * Real.log (muStar M r y / softmax (fun z => v z + Δ z) y) -
          muStar M r y * Real.log (muStar M r y / softmax v y) =
          muStar M r y * (-Δ y + Real.log (Z1 / Z0)) := by
      intro y hy
      have hmy : 0 < muStar M r y := (mem_suppSet_iff M r y).mp hy
      have hs0 : 0 < softmax v y := softmax_pos M.hnX v y
      have hs1 : 0 < softmax (fun z => v z + Δ z) y := softmax_pos M.hnX _ y
      rw [← mul_sub]
      congr 1
      rw [Real.log_div hmy.ne' hs1.ne', Real.log_div hmy.ne' hs0.ne']
      unfold softmax
      rw [Real.log_div (Real.exp_pos _).ne' hZ1.ne',
        Real.log_div (Real.exp_pos _).ne' hZ0.ne',
        Real.log_exp, Real.log_exp, Real.log_div hZ1.ne' hZ0.ne']
      ring
    rw [Finset.sum_congr rfl hterm]
    simp_rw [mul_add, mul_neg]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, sum_suppSet_muStar M r,
      one_mul]
  have hsupp_eq : ∑ y ∈ suppSet M r, muStar M r y * Δ y = ∑ y : Fin nX, muStar M r y * Δ y := by
    unfold suppSet
    classical
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs with hpos
    · rfl
    · have h0 : muStar M r y = 0 := le_antisymm (not_lt.mp hpos) (muStar_nonneg M r y)
      simp [h0]
  rw [hdiff, hsupp_eq, hratio]
  have hsm := logSumExp_smooth Finset.univ (softmax v) Δ
    (fun y _ => softmax_nonneg M.hnX v y) (softmax_sum M.hnX v)
  have hlin : ∑ y : Fin nX, (softmax v y - muStar M r y) * Δ y =
      (∑ y : Fin nX, softmax v y * Δ y) - ∑ y : Fin nX, muStar M r y * Δ y := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
  linarith

def xiStep (M : TabularInstance nX nA) (j : ℕ) (φ : Logits nX nA)
    (ω : StepOutcome nX nA) : ℝ :=
  stepSize M j * ∑ r : Row nX nA, rowWeight M r *
    ∑ y : Fin nX, (softmax (φ r) y - muStar M r y) *
      ((1 - M.γ) * indicator (ω r).1.1 y + M.γ * indicator (ω r).2 y -
        bellmanOp M (softmaxRowwise φ) r y)

lemma bellmanOp_nonneg (M : TabularInstance nX nA) {μ : DistMat nX nA}
    (hμ0 : ∀ r y, 0 ≤ μ r y) (r : Row nX nA) (y : Fin nX) :
    0 ≤ bellmanOp M μ r y := by
  unfold bellmanOp
  have h1 : 0 ≤ (1 - M.γ) * M.P r y := mul_nonneg (sub_pos.mpr M.hγ_lt).le (M.hP_nonneg r y)
  have h2 : 0 ≤ M.γ * ∑ r', Q M r r' * μ r' y :=
    mul_nonneg M.hγ_pos.le (Finset.sum_nonneg (fun r' _ => mul_nonneg (Q_nonneg M r r') (hμ0 r' y)))
  linarith

lemma bellmanOp_sum (M : TabularInstance nX nA) {μ : DistMat nX nA}
    (hμ1 : ∀ r, ∑ y, μ r y = 1) (r : Row nX nA) :
    ∑ y : Fin nX, bellmanOp M μ r y = 1 := by
  unfold bellmanOp
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, M.hP_sum r, mul_one, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hμ1, mul_one, Q_sum M r, mul_one]
  ring

lemma condExp_xiStep (M : TabularInstance nX nA) (j : ℕ) (φ : Logits nX nA) :
    condExp M φ (xiStep M j φ) = 0 := by
  unfold xiStep
  rw [condExp_const_mul, condExp_sum]
  have hzero : ∀ r : Row nX nA,
      condExp M φ (fun ω => rowWeight M r * ∑ y : Fin nX, (softmax (φ r) y - muStar M r y) *
        ((1 - M.γ) * indicator (ω r).1.1 y + M.γ * indicator (ω r).2 y -
          bellmanOp M (softmaxRowwise φ) r y)) = 0 := by
    intro r
    rw [condExp_const_mul, condExp_sum]
    have hinner : ∀ y : Fin nX,
        condExp M φ (fun ω => (softmax (φ r) y - muStar M r y) *
          ((1 - M.γ) * indicator (ω r).1.1 y + M.γ * indicator (ω r).2 y -
            bellmanOp M (softmaxRowwise φ) r y)) = 0 := by
      intro y
      rw [condExp_const_mul, condExp_sub, condExp_row_backup, condExp_const, sub_self, mul_zero]
    simp [hinner]
  simp [hzero]

lemma abs_xiStep_le (M : TabularInstance nX nA) (j : ℕ) (φ : Logits nX nA)
    (ω : StepOutcome nX nA) :
    |xiStep M j φ ω| ≤ 2 * totalWeight M * stepSize M j := by
  unfold xiStep
  rw [abs_mul, abs_of_pos (stepSize_pos M j)]
  have hrow : ∀ r : Row nX nA,
      |∑ y : Fin nX, (softmax (φ r) y - muStar M r y) *
        ((1 - M.γ) * indicator (ω r).1.1 y + M.γ * indicator (ω r).2 y -
          bellmanOp M (softmaxRowwise φ) r y)| ≤ 2 := by
    intro r
    have hcs := cauchy_schwarz_finset Finset.univ
      (fun y => softmax (φ r) y - muStar M r y)
      (fun y => (1 - M.γ) * indicator (ω r).1.1 y + M.γ * indicator (ω r).2 y -
        bellmanOp M (softmaxRowwise φ) r y)
    have h1 : ∑ y : Fin nX, (softmax (φ r) y - muStar M r y) ^ 2 ≤ 2 :=
      prob_diff_sq_sum_le_two (softmax_nonneg M.hnX (φ r)) (softmax_sum M.hnX (φ r))
        (muStar_nonneg M r) (muStar_sum M r)
    have h2 : ∑ y : Fin nX, ((1 - M.γ) * indicator (ω r).1.1 y + M.γ * indicator (ω r).2 y -
        bellmanOp M (softmaxRowwise φ) r y) ^ 2 ≤ 2 :=
      prob_diff_sq_sum_le_two (backup_vec_nonneg M (ω r)) (backup_vec_sum M (ω r))
        (bellmanOp_nonneg M (fun r' y => softmax_nonneg M.hnX (φ r') y) r)
        (bellmanOp_sum M (fun r' => softmax_sum M.hnX (φ r')) r)
    have hsq : (∑ y : Fin nX, (softmax (φ r) y - muStar M r y) *
        ((1 - M.γ) * indicator (ω r).1.1 y + M.γ * indicator (ω r).2 y -
          bellmanOp M (softmaxRowwise φ) r y)) ^ 2 ≤ 4 := by
      have h10 : 0 ≤ ∑ y : Fin nX, (softmax (φ r) y - muStar M r y) ^ 2 :=
        Finset.sum_nonneg (fun y _ => sq_nonneg _)
      have h20 : 0 ≤ ∑ y : Fin nX, ((1 - M.γ) * indicator (ω r).1.1 y + M.γ * indicator (ω r).2 y -
          bellmanOp M (softmaxRowwise φ) r y) ^ 2 := Finset.sum_nonneg (fun y _ => sq_nonneg _)
      nlinarith
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (∑ y : Fin nX, (softmax (φ r) y - muStar M r y) *
      ((1 - M.γ) * indicator (ω r).1.1 y + M.γ * indicator (ω r).2 y -
        bellmanOp M (softmaxRowwise φ) r y))]
  calc stepSize M j * |∑ r : Row nX nA, rowWeight M r *
          ∑ y : Fin nX, (softmax (φ r) y - muStar M r y) *
            ((1 - M.γ) * indicator (ω r).1.1 y + M.γ * indicator (ω r).2 y -
              bellmanOp M (softmaxRowwise φ) r y)|
      ≤ stepSize M j * ∑ r : Row nX nA, |rowWeight M r *
          ∑ y : Fin nX, (softmax (φ r) y - muStar M r y) *
            ((1 - M.γ) * indicator (ω r).1.1 y + M.γ * indicator (ω r).2 y -
              bellmanOp M (softmaxRowwise φ) r y)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (stepSize_nonneg M j)
    _ ≤ stepSize M j * ∑ r : Row nX nA, rowWeight M r * 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => ?_)) (stepSize_nonneg M j)
        rw [abs_mul, abs_of_pos (rowWeight_pos M r)]
        exact mul_le_mul_of_nonneg_left (hrow r) (rowWeight_pos M r).le
    _ = 2 * totalWeight M * stepSize M j := by
        unfold totalWeight
        rw [← Finset.sum_mul]; ring

-- Lemma 3: Global one-step KL drift inequality
lemma LGlobal_one_step_drift (M : TabularInstance nX nA) (j : ℕ) (φ : Logits nX nA)
    (ω : StepOutcome nX nA) :
    LGlobal M (stepUpdate M j φ ω) - LGlobal M φ ≤
      -stepSize M j * (1 - (qGamma M) ^ 3) *
        (∑ r : Row nX nA, rowWeight M r * rowL2Sq (softmax (φ r)) (muStar M r)) +
      totalWeight M * (stepSize M j) ^ 2 +
      xiStep M j φ ω := by
  unfold LGlobal
  rw [← Finset.sum_sub_distrib]
  have hrow_sm : ∀ r : Row nX nA,
      rowWeight M r * klRow M r (stepUpdate M j φ ω r) - rowWeight M r * klRow M r (φ r) ≤
        rowWeight M r * ((∑ y : Fin nX, (softmax (φ r) y - muStar M r y) *
          (stepUpdate M j φ ω r y - φ r y)) + (stepSize M j) ^ 2) := by
    intro r
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (rowWeight_pos M r).le
    have hsm := klRow_smooth M r (φ r) (fun y => stepUpdate M j φ ω r y - φ r y)
    have hrew : (fun y => φ r y + (stepUpdate M j φ ω r y - φ r y)) = stepUpdate M j φ ω r := by
      funext y; ring
    rw [hrew] at hsm
    have hd2 := deltaPhi_norm_sq_le M j φ ω r
    linarith
  have hsum1 : ∑ r : Row nX nA, (rowWeight M r * klRow M r (stepUpdate M j φ ω r) -
      rowWeight M r * klRow M r (φ r)) ≤
      (∑ r : Row nX nA, rowWeight M r * ∑ y : Fin nX, (softmax (φ r) y - muStar M r y) *
        (stepUpdate M j φ ω r y - φ r y)) + totalWeight M * (stepSize M j) ^ 2 := by
    calc ∑ r : Row nX nA, (rowWeight M r * klRow M r (stepUpdate M j φ ω r) -
            rowWeight M r * klRow M r (φ r))
        ≤ ∑ r : Row nX nA, rowWeight M r * ((∑ y : Fin nX, (softmax (φ r) y - muStar M r y) *
            (stepUpdate M j φ ω r y - φ r y)) + (stepSize M j) ^ 2) := Finset.sum_le_sum (fun r _ => hrow_sm r)
      _ = (∑ r : Row nX nA, rowWeight M r * ∑ y : Fin nX, (softmax (φ r) y - muStar M r y) *
            (stepUpdate M j φ ω r y - φ r y)) + totalWeight M * (stepSize M j) ^ 2 := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          rfl
  -- Decompose linear term into deterministic drift + xiStep
  have hdecomp : ∑ r : Row nX nA, rowWeight M r * ∑ y : Fin nX, (softmax (φ r) y - muStar M r y) *
      (stepUpdate M j φ ω r y - φ r y) =
      stepSize M j * (∑ r : Row nX nA, rowWeight M r * ∑ y : Fin nX,
        (softmax (φ r) y - muStar M r y) *
          (bellmanOp M (softmaxRowwise φ) r y - softmax (φ r) y)) + xiStep M j φ ω := by
    unfold xiStep
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hmul : rowWeight M r * ∑ y : Fin nX, (softmax (φ r) y - muStar M r y) *
          (stepUpdate M j φ ω r y - φ r y) =
        stepSize M j * (rowWeight M r * ∑ y : Fin nX, (softmax (φ r) y - muStar M r y) *
          ((1 - M.γ) * indicator (ω r).1.1 y + M.γ * indicator (ω r).2 y - softmax (φ r) y)) := by
      rw [← mul_assoc, mul_comm (stepSize M j), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      unfold stepUpdate; ring
    rw [hmul]
    congr 2
    refine Finset.sum_congr rfl (fun y _ => by ring)
  -- Bound the deterministic drift using Lemma 2
  have hdrift : ∑ r : Row nX nA, rowWeight M r * ∑ y : Fin nX,
      (softmax (φ r) y - muStar M r y) *
        (bellmanOp M (softmaxRowwise φ) r y - softmax (φ r) y) ≤
      -(1 - (qGamma M) ^ 3) *
        ∑ r : Row nX nA, rowWeight M r * rowL2Sq (softmax (φ r)) (muStar M r) := by
    set u : Row nX nA → Fin nX → ℝ := fun r y => softmax (φ r) y - muStar M r y
    have hbell_diff : ∀ r y, bellmanOp M (softmaxRowwise φ) r y - softmax (φ r) y =
        M.γ * (∑ r', Q M r r' * u r' y) - u r y := by
      intro r y
      have hmu := congrFun (congrFun (muStar_bellman M) r) y
      have h1 : bellmanOp M (softmaxRowwise φ) r y - bellmanOp M (muStar M) r y =
          M.γ * ∑ r', Q M r r' * u r' y := by
        unfold bellmanOp softmaxRowwise
        simp_rw [u, mul_sub]
        rw [Finset.sum_sub_distrib, mul_sub]
        ring
      dsimp only [u]
      linarith
    have hexpand : ∑ r : Row nX nA, rowWeight M r * ∑ y : Fin nX,
        u r y * (bellmanOp M (softmaxRowwise φ) r y - softmax (φ r) y) =
        M.γ * (∑ r : Row nX nA, ∑ r' : Row nX nA, rowWeight M r * Q M r r' *
          (∑ y : Fin nX, u r y * u r' y)) -
        ∑ r : Row nX nA, rowWeight M r * (∑ y : Fin nX, (u r y) ^ 2) := by
      simp_rw [hbell_diff, mul_sub, Finset.sum_sub_distrib, mul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.mul_sum]
        have hswap : rowWeight M r * ∑ y : Fin nX, u r y * (M.γ * ∑ r', Q M r r' * u r' y) =
            M.γ * ∑ r' : Row nX nA, rowWeight M r * Q M r r' * ∑ y : Fin nX, u r y * u r' y := by
          rw [Finset.mul_sum, Finset.mul_sum]
          have h1 : ∀ y : Fin nX, rowWeight M r * (u r y * (M.γ * ∑ r', Q M r r' * u r' y)) =
              ∑ r' : Row nX nA, M.γ * (rowWeight M r * Q M r r' * (u r y * u r' y)) := by
            intro y
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun r' _ => by ring)
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun r' _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum]
        rw [← Finset.mul_sum]
        exact hswap
      · refine Finset.sum_congr rfl (fun r _ => ?_)
        congr 1
        refine Finset.sum_congr rfl (fun y _ => by ring)
    rw [hexpand]
    have hcs := weighted_cs_contraction M Finset.univ (rowWeight M)
      (fun r => (rowWeight_pos M r).le) (rowWeight_Q_le M) u
    have hγq : M.γ * (qGamma M)⁻¹ = (qGamma M) ^ 3 := by
      rw [← qGamma_pow_four M]
      field_simp [(qGamma_pos M).ne']
    have hmul := mul_le_mul_of_nonneg_left hcs M.hγ_pos.le
    rw [← mul_assoc, hγq] at hmul
    unfold rowL2Sq
    dsimp only [u] at hmul ⊢
    linarith
  have hmul_drift := mul_le_mul_of_nonneg_left hdrift (stepSize_nonneg M j)
  linarith

def CL (M : TabularInstance nX nA) : ℝ :=
  LGlobal M M.φ₀ + totalWeight M * A2Bound M

lemma CL_pos (M : TabularInstance nX nA) : 0 < CL M := by
  unfold CL
  have h1 : 0 ≤ LGlobal M M.φ₀ := LGlobal_nonneg M M.φ₀
  have h2 : 0 < totalWeight M * A2Bound M := mul_pos (totalWeight_pos M) (A2Bound_pos M)
  linarith

lemma expAt_LGlobal_le_range (M : TabularInstance nX nA) :
    ∀ k : ℕ, expAt M k (fun p => LGlobal M (phiAt M p)) ≤
      LGlobal M M.φ₀ + totalWeight M * ∑ j ∈ Finset.range k, (stepSize M j) ^ 2
  | 0 => by
      simp [expAt, pathProb, phiAt, Path]
  | k + 1 => by
      rw [expAt_step]
      have hstep : ∀ h : Path nX nA k,
          condExp M (phiAt M h) (fun ω => LGlobal M (stepUpdate M k (phiAt M h) ω)) ≤
            LGlobal M (phiAt M h) + totalWeight M * (stepSize M k) ^ 2 := by
        intro h
        have hpoint : ∀ ω : StepOutcome nX nA, 0 < stepProb M (phiAt M h) ω →
            LGlobal M (stepUpdate M k (phiAt M h) ω) ≤
              LGlobal M (phiAt M h) + totalWeight M * (stepSize M k) ^ 2 +
                xiStep M k (phiAt M h) ω := by
          intro ω _
          have hd := LGlobal_one_step_drift M k (phiAt M h) ω
          have hnonpos : 0 ≤ stepSize M k * (1 - (qGamma M) ^ 3) *
              ∑ r : Row nX nA, rowWeight M r * rowL2Sq (softmax (phiAt M h r)) (muStar M r) := by
            refine mul_nonneg (mul_nonneg (stepSize_nonneg M k) (one_sub_qGamma_cube_pos M).le) ?_
            exact Finset.sum_nonneg (fun r _ =>
              mul_nonneg (rowWeight_pos M r).le (Finset.sum_nonneg (fun y _ => sq_nonneg _)))
          linarith
        calc condExp M (phiAt M h) (fun ω => LGlobal M (stepUpdate M k (phiAt M h) ω))
            ≤ condExp M (phiAt M h) (fun ω => LGlobal M (phiAt M h) +
                totalWeight M * (stepSize M k) ^ 2 + xiStep M k (phiAt M h) ω) :=
              condExp_mono M (phiAt M h) hpoint
          _ = LGlobal M (phiAt M h) + totalWeight M * (stepSize M k) ^ 2 := by
              rw [condExp_add, condExp_const, condExp_xiStep, add_zero]
      have hexp := expAt_mono M k (fun h _ => hstep h)
      rw [expAt_add, expAt_const] at hexp
      have ih := expAt_LGlobal_le_range M k
      rw [Finset.sum_range_succ, mul_add]
      change expAt M k (fun h => condExp M (phiAt M h) (fun ω => LGlobal M (stepUpdate M k (phiAt M h) ω))) ≤ _
      linarith

lemma expAt_LGlobal_le (M : TabularInstance nX nA) (k : ℕ) :
    expAt M k (fun p => LGlobal M (phiAt M p)) ≤ CL M := by
  calc expAt M k (fun p => LGlobal M (phiAt M p))
      ≤ LGlobal M M.φ₀ + totalWeight M * ∑ j ∈ Finset.range k, (stepSize M j) ^ 2 :=
        expAt_LGlobal_le_range M k
    _ ≤ LGlobal M M.φ₀ + totalWeight M * A2Bound M := by
        have := mul_le_mul_of_nonneg_left (sum_stepSize_sq_range_le M k) (totalWeight_pos M).le
        linarith

-- Lemma 4: Shifted zero-entry logits and exact positive-support noise cancellation

def zeroMass (M : TabularInstance nX nA) (μ : DistMat nX nA) (r : Row nX nA) : ℝ :=
  ∑ z ∈ zeroSet M r, μ r z

def posGeomMean (M : TabularInstance nX nA) (μ : DistMat nX nA) (r : Row nX nA) : ℝ :=
  (∏ j ∈ suppSet M r, μ r j) ^ (1 / (suppCard M r : ℝ))

def shiftedLogit (M : TabularInstance nX nA) (φ : Logits nX nA)
    (r : Row nX nA) (z : Fin nX) : ℝ :=
  φ r z - (1 / (suppCard M r : ℝ)) * ∑ j ∈ suppSet M r, φ r j

def logZeroPotential (M : TabularInstance nX nA) (φ : Logits nX nA) (r : Row nX nA) : ℝ :=
  Real.log (∑ z ∈ zeroSet M r, Real.exp (shiftedLogit M φ r z))

lemma zeroMass_nonneg (M : TabularInstance nX nA) {μ : DistMat nX nA}
    (hμ0 : ∀ r y, 0 ≤ μ r y) (r : Row nX nA) : 0 ≤ zeroMass M μ r :=
  Finset.sum_nonneg (fun z _ => hμ0 r z)

lemma zeroMass_le_one (M : TabularInstance nX nA) {μ : DistMat nX nA}
    (hμ0 : ∀ r y, 0 ≤ μ r y) (hμ1 : ∀ r, ∑ y, μ r y = 1) (r : Row nX nA) :
    zeroMass M μ r ≤ 1 := by
  unfold zeroMass
  rw [← hμ1 r]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => hμ0 r y)

lemma suppSet_disjoint_zeroSet (M : TabularInstance nX nA) (r : Row nX nA) :
    Disjoint (suppSet M r) (zeroSet M r) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  rw [mem_suppSet_iff] at hy1
  rw [mem_zeroSet_iff] at hy2
  linarith

lemma suppSet_union_zeroSet (M : TabularInstance nX nA) (r : Row nX nA) :
    suppSet M r ∪ zeroSet M r = Finset.univ := by
  ext y
  simp only [Finset.mem_union, mem_suppSet_iff, mem_zeroSet_iff, Finset.mem_univ, iff_true]
  rcases eq_or_lt_of_le (muStar_nonneg M r y) with h0 | hpos
  · exact Or.inr h0.symm
  · exact Or.inl hpos

lemma sum_suppSet_add_zeroSet (M : TabularInstance nX nA) (r : Row nX nA) (f : Fin nX → ℝ) :
    (∑ y ∈ suppSet M r, f y) + (∑ y ∈ zeroSet M r, f y) = ∑ y : Fin nX, f y := by
  rw [← Finset.sum_union (suppSet_disjoint_zeroSet M r), suppSet_union_zeroSet M r]

lemma softmax_eq_posGeomMean_mul_exp (M : TabularInstance nX nA) (φ : Logits nX nA)
    (r : Row nX nA) (z : Fin nX) :
    softmax (φ r) z = posGeomMean M (softmaxRowwise φ) r * Real.exp (shiftedLogit M φ r z) := by
  set Z := ∑ y : Fin nX, Real.exp (φ r y)
  have hZ : 0 < Z := softmax_denom_pos M.hnX (φ r)
  have hm : (0 : ℝ) < (suppCard M r : ℝ) := Nat.cast_pos.mpr (suppCard_pos M r)
  have hprod : ∏ j ∈ suppSet M r, softmax (φ r) j =
      Real.exp (∑ j ∈ suppSet M r, φ r j) / Z ^ (suppCard M r) := by
    unfold softmax
    rw [Finset.prod_div_distrib, ← Real.exp_sum, Finset.prod_const]
    rfl
  have hgm : posGeomMean M (softmaxRowwise φ) r =
      Real.exp ((1 / (suppCard M r : ℝ)) * ∑ j ∈ suppSet M r, φ r j) / Z := by
    unfold posGeomMean softmaxRowwise
    rw [hprod, Real.div_rpow (Real.exp_pos _).le (pow_pos hZ _).le]
    congr 1
    · rw [← Real.exp_mul]; congr 1; ring
    · rw [← Real.rpow_natCast Z (suppCard M r), ← Real.rpow_mul hZ.le]
      have hmul : (suppCard M r : ℝ) * (1 / (suppCard M r : ℝ)) = 1 := by field_simp [hm.ne']
      rw [hmul, Real.rpow_one]
  rw [hgm]
  unfold softmax shiftedLogit
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  congr 2
  ring

lemma posGeomMean_pos (M : TabularInstance nX nA) {μ : DistMat nX nA}
    (hμ : ∀ r y, 0 < μ r y) (r : Row nX nA) :
    0 < posGeomMean M μ r := by
  unfold posGeomMean
  exact Real.rpow_pos_of_pos (Finset.prod_pos (fun j _ => hμ r j)) _

lemma posGeomMean_le_inv_suppCard (M : TabularInstance nX nA) (r : Row nX nA)
    {μ : DistMat nX nA}
    (hμpos : ∀ y ∈ suppSet M r, 0 < μ r y)
    (hμsum : ∑ y ∈ suppSet M r, μ r y ≤ 1) :
    posGeomMean M μ r ≤ 1 / (suppCard M r : ℝ) := by
  have hm : (0 : ℝ) < (suppCard M r : ℝ) := Nat.cast_pos.mpr (suppCard_pos M r)
  set S := ∑ j ∈ suppSet M r, μ r j
  have hSpos : 0 < S := Finset.sum_pos hμpos (suppSet_nonempty M r)
  set a := S / (suppCard M r : ℝ)
  have hapos : 0 < a := div_pos hSpos hm
  have hlog : Real.log (posGeomMean M μ r) ≤ Real.log a := by
    unfold posGeomMean
    have hprod_pos : 0 < ∏ j ∈ suppSet M r, μ r j := Finset.prod_pos hμpos
    rw [Real.log_rpow hprod_pos, Real.log_prod (suppSet M r) (fun j => μ r j) (fun j hj => (hμpos j hj).ne')]
    have hstep : ∀ j ∈ suppSet M r, Real.log (μ r j) - Real.log a ≤ μ r j / a - 1 := fun j hj => by
      rw [← Real.log_div (hμpos j hj).ne' hapos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hμpos j hj) hapos)
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, mul_one] at hsum
    have hdiv : ∑ j ∈ suppSet M r, μ r j / a = (suppCard M r : ℝ) := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      change S * a⁻¹ = (suppCard M r : ℝ)
      dsimp only [a]
      field_simp [hSpos.ne', hm.ne']
    have hsum' : ∑ j ∈ suppSet M r, Real.log (μ r j) - (suppCard M r : ℝ) * Real.log a ≤
        (suppCard M r : ℝ) - (suppCard M r : ℝ) := by
      simpa only [suppCard, hdiv] using hsum
    rw [sub_self] at hsum'
    have h1 : ∑ j ∈ suppSet M r, Real.log (μ r j) ≤ (suppCard M r : ℝ) * Real.log a := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (suppCard M r : ℝ))
    have halg : 1 / (suppCard M r : ℝ) * ((suppCard M r : ℝ) * Real.log a) = Real.log a := by
      field_simp [hm.ne']
    linarith
  have hgm_pos : 0 < posGeomMean M μ r := Real.rpow_pos_of_pos (Finset.prod_pos hμpos) _
  have hle_a : posGeomMean M μ r ≤ a := (Real.log_le_log_iff hgm_pos hapos).mp hlog
  exact le_trans hle_a (div_le_div_of_nonneg_right hμsum hm.le)

lemma zeroMass_eq_posGeomMean_mul_exp (M : TabularInstance nX nA) (φ : Logits nX nA)
    (r : Row nX nA) (hZ : (zeroSet M r).Nonempty) :
    zeroMass M (softmaxRowwise φ) r =
      posGeomMean M (softmaxRowwise φ) r * Real.exp (logZeroPotential M φ r) := by
  unfold zeroMass logZeroPotential softmaxRowwise
  have hsum_pos : 0 < ∑ z ∈ zeroSet M r, Real.exp (shiftedLogit M φ r z) :=
    Finset.sum_pos (fun z _ => Real.exp_pos _) hZ
  rw [Real.exp_log hsum_pos, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  exact softmax_eq_posGeomMean_mul_exp M φ r z

-- Lemma 4(2): Exact pathwise increment of shiftedLogit (positive-support noise cancels identically)
lemma shiftedLogit_increment (M : TabularInstance nX nA) (j : ℕ) (φ : Logits nX nA)
    (ω : StepOutcome nX nA) (r : Row nX nA) (hQ : 0 < Q M r (ω r).1)
    {z : Fin nX} (hz : z ∈ zeroSet M r) :
    shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z =
      stepSize M j *
        ((M.γ * indicator (ω r).2 z - softmax (φ r) z) +
          (1 / (suppCard M r : ℝ)) *
            ∑ w ∈ zeroSet M r, (M.γ * indicator (ω r).2 w - softmax (φ r) w)) := by
  have hPpos : 0 < M.P r (ω r).1.1 := by
    by_contra hle
    have hP0 : M.P r (ω r).1.1 = 0 := le_antisymm (not_lt.mp hle) (M.hP_nonneg r (ω r).1.1)
    unfold Q at hQ; rw [hP0, zero_mul] at hQ; exact lt_irrefl 0 hQ
  have hind0 : ∀ w ∈ zeroSet M r, indicator (ω r).1.1 w = 0 := by
    intro w hw
    rw [mem_zeroSet_iff] at hw
    have hPw : M.P r w = 0 := P_eq_zero_of_muStar_eq_zero M hw
    have hne : (ω r).1.1 ≠ w := fun heq => by rw [heq] at hPpos; linarith
    simp [indicator, hne]
  have hdelta_zero : ∀ w ∈ zeroSet M r,
      stepUpdate M j φ ω r w - φ r w = stepSize M j * (M.γ * indicator (ω r).2 w - softmax (φ r) w) := by
    intro w hw
    unfold stepUpdate
    rw [hind0 w hw]; ring
  have hsum_all_zero : ∑ y : Fin nX, (stepUpdate M j φ ω r y - φ r y) = 0 := by
    have hrew : ∀ y : Fin nX, stepUpdate M j φ ω r y - φ r y =
        stepSize M j * ((1 - M.γ) * indicator (ω r).1.1 y + M.γ * indicator (ω r).2 y - softmax (φ r) y) := by
      intro y; unfold stepUpdate; ring
    simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, backup_vec_sum M (ω r),
      softmax_sum M.hnX (φ r), sub_self, mul_zero]
  have hsum_supp : ∑ y ∈ suppSet M r, (stepUpdate M j φ ω r y - φ r y) =
      -(∑ w ∈ zeroSet M r, (stepUpdate M j φ ω r w - φ r w)) := by
    have hsplit := sum_suppSet_add_zeroSet M r (fun y => stepUpdate M j φ ω r y - φ r y)
    linarith
  unfold shiftedLogit
  have hdiff_eq : (stepUpdate M j φ ω r z - 1 / (suppCard M r : ℝ) * ∑ y ∈ suppSet M r, stepUpdate M j φ ω r y) -
      (φ r z - 1 / (suppCard M r : ℝ) * ∑ y ∈ suppSet M r, φ r y) =
      (stepUpdate M j φ ω r z - φ r z) -
        1 / (suppCard M r : ℝ) * ∑ y ∈ suppSet M r, (stepUpdate M j φ ω r y - φ r y) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hdiff_eq, hsum_supp, hdelta_zero z hz]
  have hsum_z : ∑ w ∈ zeroSet M r, (stepUpdate M j φ ω r w - φ r w) =
      stepSize M j * ∑ w ∈ zeroSet M r, (M.γ * indicator (ω r).2 w - softmax (φ r) w) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hdelta_zero
  rw [hsum_z]
  ring

-- Proposition 1: Universal non-asymptotic boundary lower bound
lemma logZeroPotential_one_step_ge (M : TabularInstance nX nA) (j : ℕ) (φ : Logits nX nA)
    (ω : StepOutcome nX nA) (r : Row nX nA) (hQ : 0 < Q M r (ω r).1)
    (hZ : (zeroSet M r).Nonempty) :
    logZeroPotential M (stepUpdate M j φ ω) r - logZeroPotential M φ r ≥
      -2 * stepSize M j * zeroMass M (softmaxRowwise φ) r := by
  set ε := zeroMass M (softmaxRowwise φ) r
  have hε_pos : 0 < ε :=
    Finset.sum_pos (fun z _ => softmax_pos M.hnX (φ r) z) hZ
  set Z0 := ∑ z ∈ zeroSet M r, Real.exp (shiftedLogit M φ r z)
  set Z1 := ∑ z ∈ zeroSet M r, Real.exp (shiftedLogit M (stepUpdate M j φ ω) r z)
  have hZ0_pos : 0 < Z0 := Finset.sum_pos (fun z _ => Real.exp_pos _) hZ
  have hZ1_pos : 0 < Z1 := Finset.sum_pos (fun z _ => Real.exp_pos _) hZ
  let p : Fin nX → ℝ := fun z => softmax (φ r) z / ε
  let d : Fin nX → ℝ := fun z => shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z
  have hp0 : ∀ z ∈ zeroSet M r, 0 ≤ p z := fun z _ =>
    div_nonneg (softmax_nonneg M.hnX (φ r) z) hε_pos.le
  have hp1 : ∑ z ∈ zeroSet M r, p z = 1 := by
    dsimp only [p]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    change ε * ε⁻¹ = 1
    exact mul_inv_cancel₀ hε_pos.ne'
  have hratio : Z1 / Z0 = ∑ z ∈ zeroSet M r, p z * Real.exp (d z) := by
    have hgm_pos : 0 < posGeomMean M (softmaxRowwise φ) r :=
      posGeomMean_pos M (fun r' y => softmax_pos M.hnX (φ r') y) r
    have hε_eq : ε = posGeomMean M (softmaxRowwise φ) r * Z0 := by
      have h := zeroMass_eq_posGeomMean_mul_exp M φ r hZ
      unfold logZeroPotential at h
      rwa [Real.exp_log hZ0_pos] at h
    dsimp only [Z1, p, d]
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hsoft := softmax_eq_posGeomMean_mul_exp M φ r z
    have hexp_add : Real.exp (shiftedLogit M (stepUpdate M j φ ω) r z) =
        Real.exp (shiftedLogit M φ r z) * Real.exp (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp_add, hsoft, hε_eq]
    field_simp [hgm_pos.ne', hZ0_pos.ne']
  have hdiff : logZeroPotential M (stepUpdate M j φ ω) r - logZeroPotential M φ r =
      Real.log (∑ z ∈ zeroSet M r, p z * Real.exp (d z)) := by
    unfold logZeroPotential
    rw [← Real.log_div hZ1_pos.ne' hZ0_pos.ne', hratio]
  rw [hdiff]
  have hconv := logSumExp_convex (zeroSet M r) p d hp0 hp1
  have hd_ge : ∀ z ∈ zeroSet M r, d z ≥ -stepSize M j * (softmax (φ r) z + (1 / (suppCard M r : ℝ)) * ε) := by
    intro z hz
    dsimp only [d]
    rw [shiftedLogit_increment M j φ ω r hQ hz]
    have h1 : 0 ≤ M.γ * indicator (ω r).2 z :=
      mul_nonneg M.hγ_pos.le (by unfold indicator; split_ifs <;> norm_num)
    have h2 : 0 ≤ ∑ w ∈ zeroSet M r, M.γ * indicator (ω r).2 w :=
      Finset.sum_nonneg (fun w _ => mul_nonneg M.hγ_pos.le (by unfold indicator; split_ifs <;> norm_num))
    have hsum_split : ∑ w ∈ zeroSet M r, (M.γ * indicator (ω r).2 w - softmax (φ r) w) =
        (∑ w ∈ zeroSet M r, M.γ * indicator (ω r).2 w) - ε := by
      rw [Finset.sum_sub_distrib]; rfl
    rw [hsum_split]
    have hm_nonneg : 0 ≤ 1 / (suppCard M r : ℝ) := by positivity
    have hinner : -(softmax (φ r) z + 1 / (suppCard M r : ℝ) * ε) ≤
        M.γ * indicator (ω r).2 z - softmax (φ r) z +
          1 / (suppCard M r : ℝ) * ((∑ w ∈ zeroSet M r, M.γ * indicator (ω r).2 w) - ε) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hinner (stepSize_nonneg M j)
    linarith
  have hsum_ge : ∑ z ∈ zeroSet M r, p z * d z ≥ -2 * stepSize M j * ε := by
    have hle1 : ∑ z ∈ zeroSet M r, p z * (-stepSize M j * (softmax (φ r) z + 1 / (suppCard M r : ℝ) * ε)) ≤
        ∑ z ∈ zeroSet M r, p z * d z :=
      Finset.sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (hd_ge z hz) (hp0 z hz))
    have hbound : ∑ z ∈ zeroSet M r, p z * (softmax (φ r) z + 1 / (suppCard M r : ℝ) * ε) ≤ 2 * ε := by
      have hterm : ∀ z ∈ zeroSet M r, p z * (softmax (φ r) z + 1 / (suppCard M r : ℝ) * ε) ≤
          p z * (2 * ε) := by
        intro z hz
        have hle_ε : softmax (φ r) z ≤ ε :=
          Finset.single_le_sum (fun w _ => softmax_nonneg M.hnX (φ r) w) hz
        have hm1 : (1 : ℝ) ≤ (suppCard M r : ℝ) := by exact_mod_cast suppCard_pos M r
        have hinv : 1 / (suppCard M r : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hm1
        have hinner : softmax (φ r) z + 1 / (suppCard M r : ℝ) * ε ≤ 2 * ε := by nlinarith
        exact mul_le_mul_of_nonneg_left hinner (hp0 z hz)
      calc ∑ z ∈ zeroSet M r, p z * (softmax (φ r) z + 1 / (suppCard M r : ℝ) * ε)
          ≤ ∑ z ∈ zeroSet M r, p z * (2 * ε) := Finset.sum_le_sum hterm
        _ = 2 * ε := by rw [← Finset.sum_mul, hp1, one_mul]
    have hrew : ∑ z ∈ zeroSet M r, p z * (-stepSize M j * (softmax (φ r) z + 1 / (suppCard M r : ℝ) * ε)) =
        -stepSize M j * ∑ z ∈ zeroSet M r, p z * (softmax (φ r) z + 1 / (suppCard M r : ℝ) * ε) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => by ring)
    rw [hrew] at hle1
    nlinarith [stepSize_nonneg M j]
  linarith

lemma exp_neg_logZeroPotential_pathwise (M : TabularInstance nX nA) (r : Row nX nA)
    (hZ : (zeroSet M r).Nonempty) :
    ∀ (k : ℕ) (p : Path nX nA k), 0 < pathProb M p →
      Real.exp (-logZeroPotential M (phiAt M p) r) ≤
        Real.exp (-logZeroPotential M M.φ₀ r) +
          (2 * Real.exp (2 * M.c) / (suppCard M r : ℝ)) * Gamma M k := by
  intro k
  induction k with
  | zero =>
      intro p _
      simp [phiAt, Gamma]
  | succ k ih =>
      rintro ⟨h, ω⟩ hp
      have hh_pos : 0 < pathProb M h := by
        by_contra hle
        have h0 : pathProb M h = 0 := le_antisymm (not_lt.mp hle) (pathProb_nonneg M h)
        simp [pathProb, h0] at hp
      have hω_pos : 0 < stepProb M (phiAt M h) ω := by
        by_contra hle
        have h0 : stepProb M (phiAt M h) ω = 0 :=
          le_antisymm (not_lt.mp hle) (stepProb_nonneg M (phiAt M h) ω)
        simp [pathProb, h0] at hp
      have hQ : 0 < Q M r (ω r).1 := stepProb_pos_Q_pos M (phiAt M h) ω hω_pos r
      set φ := phiAt M h
      set φ' := stepUpdate M k φ ω
      set u := -(logZeroPotential M φ' r - logZeroPotential M φ r)
      set v := 2 * stepSize M k * zeroMass M (softmaxRowwise φ) r
      have huv : u ≤ v := by
        have hge := logZeroPotential_one_step_ge M k φ ω r hQ hZ
        dsimp only [u, v]; linarith
      have hv0 : 0 ≤ v :=
        mul_nonneg (mul_nonneg (by norm_num) (stepSize_nonneg M k))
          (zeroMass_nonneg M (fun r' y => softmax_nonneg M.hnX (φ r') y) r)
      have hvC : v ≤ 2 * M.c := by
        have h1 := stepSize_le_c M k
        have h2 : zeroMass M (softmaxRowwise φ) r ≤ 1 :=
          zeroMass_le_one M (fun r' y => softmax_nonneg M.hnX (φ r') y)
            (fun r' => softmax_sum M.hnX (φ r')) r
        have h3 := stepSize_nonneg M k
        have h4 := zeroMass_nonneg M (fun r' y => softmax_nonneg M.hnX (φ r') y) r
        dsimp only [v]; nlinarith
      have hexp_u := exp_sub_one_le_of_le huv hv0 hvC
      set U := Real.exp (-logZeroPotential M φ r)
      set U' := Real.exp (-logZeroPotential M φ' r)
      have hU_pos : 0 < U := Real.exp_pos _
      have hdiff_U : U' - U = U * (Real.exp u - 1) := by
        dsimp only [U, U', u]
        rw [mul_sub, mul_one, ← Real.exp_add]
        congr 2; ring
      have hUε_le : U * zeroMass M (softmaxRowwise φ) r ≤ 1 / (suppCard M r : ℝ) := by
        rw [zeroMass_eq_posGeomMean_mul_exp M φ r hZ]
        have hcancel : U * (posGeomMean M (softmaxRowwise φ) r * Real.exp (logZeroPotential M φ r)) =
            posGeomMean M (softmaxRowwise φ) r := by
          dsimp only [U]
          rw [mul_comm (posGeomMean M (softmaxRowwise φ) r), ← mul_assoc, ← Real.exp_add]
          simp
        rw [hcancel]
        have hsum_le : ∑ y ∈ suppSet M r, softmaxRowwise φ r y ≤ 1 := by
          unfold softmaxRowwise
          rw [← softmax_sum M.hnX (φ r)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun y _ _ => softmax_nonneg M.hnX (φ r) y)
        exact posGeomMean_le_inv_suppCard M r (fun y _ => softmax_pos M.hnX (φ r) y) hsum_le
      have hstep_U : U' - U ≤ (2 * Real.exp (2 * M.c) / (suppCard M r : ℝ)) * stepSize M k := by
        rw [hdiff_U]
        have hpos_fac : 0 ≤ 2 * Real.exp (2 * M.c) * stepSize M k :=
          mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (stepSize_nonneg M k)
        calc U * (Real.exp u - 1)
            ≤ U * (Real.exp (2 * M.c) * v) := mul_le_mul_of_nonneg_left hexp_u hU_pos.le
          _ = 2 * Real.exp (2 * M.c) * stepSize M k * (U * zeroMass M (softmaxRowwise φ) r) := by
              dsimp only [v]; ring
          _ ≤ 2 * Real.exp (2 * M.c) * stepSize M k * (1 / (suppCard M r : ℝ)) :=
              mul_le_mul_of_nonneg_left hUε_le hpos_fac
          _ = (2 * Real.exp (2 * M.c) / (suppCard M r : ℝ)) * stepSize M k := by ring
      have hih := ih h hh_pos
      have hG : Gamma M (k + 1) = Gamma M k + stepSize M k := by
        unfold Gamma; rw [Finset.sum_range_succ]
      change U' ≤ Real.exp (-logZeroPotential M M.φ₀ r) +
        (2 * Real.exp (2 * M.c) / (suppCard M r : ℝ)) * Gamma M (k + 1)
      rw [hG, mul_add]
      linarith

lemma entropy_le_log_card (M : TabularInstance nX nA) (r : Row nX nA) :
    ∑ j ∈ suppSet M r, muStar M r j * Real.log (1 / muStar M r j) ≤ Real.log (nX : ℝ) := by
  have hm : (0 : ℝ) < (suppCard M r : ℝ) := Nat.cast_pos.mpr (suppCard_pos M r)
  have hls := log_sum_ineq_finset (suppSet M r) (muStar M r) (fun _ => 1 / (suppCard M r : ℝ))
    (fun j _ => muStar_nonneg M r j) (fun _ _ => by positivity)
    (by rw [sum_suppSet_muStar M r]; norm_num)
  have hsum_q : ∑ _j ∈ suppSet M r, (1 / (suppCard M r : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    change (suppCard M r : ℝ) * (1 / (suppCard M r : ℝ)) = 1
    field_simp [hm.ne']
  rw [sum_suppSet_muStar M r, hsum_q, div_one, Real.log_one, mul_zero] at hls
  have hrew : ∑ j ∈ suppSet M r, (if 0 < muStar M r j then
      muStar M r j * Real.log (muStar M r j / (1 / (suppCard M r : ℝ))) else 0) =
      Real.log (suppCard M r : ℝ) - ∑ j ∈ suppSet M r, muStar M r j * Real.log (1 / muStar M r j) := by
    have hterm : ∀ j ∈ suppSet M r,
        (if 0 < muStar M r j then
          muStar M r j * Real.log (muStar M r j / (1 / (suppCard M r : ℝ))) else 0) =
        muStar M r j * Real.log (suppCard M r : ℝ) - muStar M r j * Real.log (1 / muStar M r j) := by
      intro j hj
      have hpos : 0 < muStar M r j := (mem_suppSet_iff M r j).mp hj
      simp only [hpos, ↓reduceIte]
      have hdiv : muStar M r j / (1 / (suppCard M r : ℝ)) = muStar M r j * (suppCard M r : ℝ) := by
        field_simp [hm.ne']
      rw [hdiv, Real.log_mul hpos.ne' hm.ne', Real.log_div one_ne_zero hpos.ne', Real.log_one, zero_sub]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_suppSet_muStar M r,
      one_mul]
  rw [hrew] at hls
  have hcard_le : (suppCard M r : ℝ) ≤ (nX : ℝ) := by
    have h1 : suppCard M r ≤ Fintype.card (Fin nX) := Finset.card_le_univ _
    simpa [Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr h1
  have hlog_le : Real.log (suppCard M r : ℝ) ≤ Real.log (nX : ℝ) :=
    Real.log_le_log hm hcard_le
  linarith

lemma posGeomMean_ge_on_kl_levelset (M : TabularInstance nX nA) (r : Row nX nA)
    (φ : Logits nX nA) {B : ℝ} (hB : klRow M r (φ r) ≤ B) :
    Real.exp (-(B + Real.log (nX : ℝ)) / ((suppCard M r : ℝ) * pMin M)) ≤
      posGeomMean M (softmaxRowwise φ) r := by
  have hm : (0 : ℝ) < (suppCard M r : ℝ) := Nat.cast_pos.mpr (suppCard_pos M r)
  have hpmin : 0 < pMin M := pMin_pos M
  have hkl_split : ∑ j ∈ suppSet M r, muStar M r j * Real.log (1 / softmax (φ r) j) =
      klRow M r (φ r) + ∑ j ∈ suppSet M r, muStar M r j * Real.log (1 / muStar M r j) := by
    unfold klRow
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hmy : 0 < muStar M r j := (mem_suppSet_iff M r j).mp hj
    have hsy : 0 < softmax (φ r) j := softmax_pos M.hnX (φ r) j
    rw [Real.log_div one_ne_zero hsy.ne', Real.log_div hmy.ne' hsy.ne',
      Real.log_div one_ne_zero hmy.ne', Real.log_one]
    ring
  have hent := entropy_le_log_card M r
  have hpmin_sum : pMin M * ∑ j ∈ suppSet M r, Real.log (1 / softmax (φ r) j) ≤
      B + Real.log (nX : ℝ) := by
    calc pMin M * ∑ j ∈ suppSet M r, Real.log (1 / softmax (φ r) j)
        = ∑ j ∈ suppSet M r, pMin M * Real.log (1 / softmax (φ r) j) := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ suppSet M r, muStar M r j * Real.log (1 / softmax (φ r) j) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hmy : 0 < muStar M r j := (mem_suppSet_iff M r j).mp hj
          have hsy : 0 < softmax (φ r) j := softmax_pos M.hnX (φ r) j
          have hsy1 : softmax (φ r) j ≤ 1 := softmax_le_one M.hnX (φ r) j
          have hlog0 : 0 ≤ Real.log (1 / softmax (φ r) j) :=
            Real.log_nonneg ((one_le_div hsy).mpr hsy1)
          exact mul_le_mul_of_nonneg_right (pMin_le M hmy) hlog0
      _ ≤ B + Real.log (nX : ℝ) := by linarith
  have hgm_pos : 0 < posGeomMean M (softmaxRowwise φ) r :=
    posGeomMean_pos M (fun r' y => softmax_pos M.hnX (φ r') y) r
  have hlog_gm : Real.log (posGeomMean M (softmaxRowwise φ) r) =
      -(1 / (suppCard M r : ℝ)) * ∑ j ∈ suppSet M r, Real.log (1 / softmax (φ r) j) := by
    unfold posGeomMean softmaxRowwise
    have hprod_pos : 0 < ∏ j ∈ suppSet M r, softmax (φ r) j :=
      Finset.prod_pos (fun j _ => softmax_pos M.hnX (φ r) j)
    rw [Real.log_rpow hprod_pos, Real.log_prod (suppSet M r) (fun j => softmax (φ r) j)
      (fun j _ => (softmax_pos M.hnX (φ r) j).ne')]
    have hneg : ∑ j ∈ suppSet M r, Real.log (1 / softmax (φ r) j) =
        -(∑ j ∈ suppSet M r, Real.log (softmax (φ r) j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Real.log_div one_ne_zero (softmax_pos M.hnX (φ r) j).ne', Real.log_one, zero_sub]
    rw [hneg]; ring
  rw [← Real.exp_log hgm_pos]
  apply Real.exp_le_exp.mpr
  rw [hlog_gm]
  have hdiv : ∑ j ∈ suppSet M r, Real.log (1 / softmax (φ r) j) ≤ (B + Real.log (nX : ℝ)) / pMin M := by
    rw [le_div_iff₀ hpmin]; linarith
  have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 1 / (suppCard M r : ℝ))
  have halg : -(1 / (suppCard M r : ℝ) * ((B + Real.log (nX : ℝ)) / pMin M)) =
      -(B + Real.log (nX : ℝ)) / ((suppCard M r : ℝ) * pMin M) := by
    field_simp [hm.ne', hpmin.ne']
  linarith

theorem boundary_lower_bound (M : TabularInstance nX nA) (r : Row nX nA)
    (hZ : (zeroSet M r).Nonempty) :
    ∃ c_lb : ℝ, 0 < c_lb ∧ ∀ k : ℕ,
      c_lb / (1 + Gamma M k) ^ 2 ≤ rowZeroErr M r k := by
  set g₀ := Real.exp (-(2 * CL M + Real.log (nX : ℝ)) / ((suppCard M r : ℝ) * pMin M))
  have hg₀ : 0 < g₀ := Real.exp_pos _
  set A₀ := Real.exp (-logZeroPotential M M.φ₀ r)
  set B₀ := 2 * Real.exp (2 * M.c) / (suppCard M r : ℝ)
  set D₀ := max A₀ B₀
  have hA₀ : 0 < A₀ := Real.exp_pos _
  have hB₀ : 0 < B₀ := div_pos (mul_pos (by norm_num) (Real.exp_pos _))
    (Nat.cast_pos.mpr (suppCard_pos M r))
  have hD₀ : 0 < D₀ := lt_of_lt_of_le hA₀ (le_max_left _ _)
  set Kr : ℝ := ((zeroSet M r).card : ℝ)
  have hKr : 0 < Kr := Nat.cast_pos.mpr (Finset.card_pos.mpr hZ)
  refine ⟨g₀ ^ 2 / (2 * Kr * D₀ ^ 2), by positivity, fun k => ?_⟩
  let Em : Path nX nA k → Prop := fun p => LGlobal M (phiAt M p) ≤ 2 * CL M
  have hprob : (1 / 2 : ℝ) ≤ probAt M k Em := by
    have hcomp : probAt M k (fun p => 2 * CL M < LGlobal M (phiAt M p)) ≤ 1 / 2 := by
      have hm := markov_gt M k (fun p _ => LGlobal_nonneg M (phiAt M p))
        (mul_pos (by norm_num : (0 : ℝ) < 2) (CL_pos M))
      have hle := expAt_LGlobal_le M k
      have hdiv : expAt M k (fun p => LGlobal M (phiAt M p)) / (2 * CL M) ≤ 1 / 2 := by
        rw [div_le_iff₀ (mul_pos (by norm_num) (CL_pos M))]
        linarith
      exact le_trans hm hdiv
    have hnot : (fun p => ¬ Em p) = (fun p => 2 * CL M < LGlobal M (phiAt M p)) := by
      funext p; exact propext not_le
    have hc := probAt_compl M k Em
    rw [hnot] at hc
    linarith
  have hpoint : ∀ p : Path nX nA k, 0 < pathProb M p →
      (by classical exact if Em p then 1 else 0) *
        (g₀ ^ 2 / (Kr * D₀ ^ 2 * (1 + Gamma M k) ^ 2)) ≤
      ∑ z : Fin nX, if muStar M r z = 0 then (muAt M p r z) ^ 2 else 0 := by
    intro p hp
    classical
    split_ifs with hEm
    · rw [one_mul]
      have hkl_le : klRow M r (phiAt M p r) ≤ 2 * CL M := by
        have h1 : rowWeight M r * klRow M r (phiAt M p r) ≤ LGlobal M (phiAt M p) :=
          Finset.single_le_sum (fun r' _ => mul_nonneg (rowWeight_pos M r').le
            (klRow_nonneg M r' (phiAt M p r'))) (Finset.mem_univ r)
        have hw1 : 1 ≤ rowWeight M r := rowWeight_ge_one M r
        have hkl0 : 0 ≤ klRow M r (phiAt M p r) := klRow_nonneg M r (phiAt M p r)
        nlinarith [hEm]
      have hgm_ge : g₀ ≤ posGeomMean M (muAt M p) r :=
        posGeomMean_ge_on_kl_levelset M r (phiAt M p) hkl_le
      have hU_le : Real.exp (-logZeroPotential M (phiAt M p) r) ≤ D₀ * (1 + Gamma M k) := by
        have hpath := exp_neg_logZeroPotential_pathwise M r hZ k p hp
        have hG0 : 0 ≤ Gamma M k := Gamma_nonneg M k
        have h1 : A₀ ≤ D₀ := le_max_left _ _
        have h2 : B₀ ≤ D₀ := le_max_right _ _
        nlinarith
      have hε_ge : g₀ / (D₀ * (1 + Gamma M k)) ≤ zeroMass M (muAt M p) r := by
        unfold muAt
        rw [zeroMass_eq_posGeomMean_mul_exp M (phiAt M p) r hZ]
        have hexp_inv : Real.exp (logZeroPotential M (phiAt M p) r) =
            (Real.exp (-logZeroPotential M (phiAt M p) r))⁻¹ := by
          rw [Real.exp_neg, inv_inv]
        rw [hexp_inv, ← div_eq_mul_inv]
        have hU_pos : 0 < Real.exp (-logZeroPotential M (phiAt M p) r) := Real.exp_pos _
        calc g₀ / (D₀ * (1 + Gamma M k))
            ≤ g₀ / Real.exp (-logZeroPotential M (phiAt M p) r) :=
              div_le_div_of_nonneg_left hg₀.le hU_pos hU_le
          _ ≤ posGeomMean M (softmaxRowwise (phiAt M p)) r / Real.exp (-logZeroPotential M (phiAt M p) r) :=
              div_le_div_of_nonneg_right hgm_ge hU_pos.le
      have hcs := sum_sq_le_card_mul_sum_sq (zeroSet M r) (fun z => muAt M p r z)
      have hsum_eq : ∑ z ∈ zeroSet M r, (muAt M p r z) ^ 2 =
          ∑ z : Fin nX, if muStar M r z = 0 then (muAt M p r z) ^ 2 else 0 := by
        unfold zeroSet; classical rw [Finset.sum_filter]
      rw [hsum_eq] at hcs
      have hsq_ge : (g₀ / (D₀ * (1 + Gamma M k))) ^ 2 ≤ (zeroMass M (muAt M p) r) ^ 2 := by
        have hlhs0 : 0 ≤ g₀ / (D₀ * (1 + Gamma M k)) :=
          div_nonneg hg₀.le (mul_nonneg hD₀.le (by linarith [Gamma_nonneg M k]))
        exact sq_le_sq' (by linarith [zeroMass_nonneg M (fun r' y => softmax_nonneg M.hnX (phiAt M p r') y) r]) hε_ge
      have hdiv_cs : (zeroMass M (muAt M p) r) ^ 2 / Kr ≤
          ∑ z : Fin nX, if muStar M r z = 0 then (muAt M p r z) ^ 2 else 0 := by
        rw [div_le_iff₀ hKr]
        unfold zeroMass
        dsimp only [Kr]
        linarith
      calc g₀ ^ 2 / (Kr * D₀ ^ 2 * (1 + Gamma M k) ^ 2)
          = (g₀ / (D₀ * (1 + Gamma M k))) ^ 2 / Kr := by
              rw [div_pow, mul_pow]; field_simp [hKr.ne', hD₀.ne', (by linarith [Gamma_nonneg M k] : 1 + Gamma M k ≠ 0)]
        _ ≤ (zeroMass M (muAt M p) r) ^ 2 / Kr := div_le_div_of_nonneg_right hsq_ge hKr.le
        _ ≤ ∑ z : Fin nX, if muStar M r z = 0 then (muAt M p r z) ^ 2 else 0 := hdiv_cs
    · rw [zero_mul]
      exact Finset.sum_nonneg (fun z _ => by split_ifs <;> positivity)
  have hexp := expAt_mono M k hpoint
  have hLHS : expAt M k (fun p => (by classical exact if Em p then 1 else 0) *
      (g₀ ^ 2 / (Kr * D₀ ^ 2 * (1 + Gamma M k) ^ 2))) =
      probAt M k Em * (g₀ ^ 2 / (Kr * D₀ ^ 2 * (1 + Gamma M k) ^ 2)) := by
    unfold probAt expAt
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p _ => by ring)
  rw [hLHS] at hexp
  have hval_nonneg : 0 ≤ g₀ ^ 2 / (Kr * D₀ ^ 2 * (1 + Gamma M k) ^ 2) := by
    have : 0 < 1 + Gamma M k := by linarith [Gamma_nonneg M k]
    positivity
  have hGpos : 0 < 1 + Gamma M k := by linarith [Gamma_nonneg M k]
  calc g₀ ^ 2 / (2 * Kr * D₀ ^ 2) / (1 + Gamma M k) ^ 2
      = (1 / 2) * (g₀ ^ 2 / (Kr * D₀ ^ 2 * (1 + Gamma M k) ^ 2)) := by
          field_simp [hKr.ne', hD₀.ne', hGpos.ne']
    _ ≤ probAt M k Em * (g₀ ^ 2 / (Kr * D₀ ^ 2 * (1 + Gamma M k) ^ 2)) :=
        mul_le_mul_of_nonneg_right hprob hval_nonneg
    _ ≤ rowZeroErr M r k := hexp

lemma rowZeroErr_isBigOmega (M : TabularInstance nX nA) (r : Row nX nA)
    (hZ : (zeroSet M r).Nonempty) :
    IsBigOmega (rowZeroErr M r) (fun k => (k : ℝ) ^ (-(2 * (1 - M.b)))) := by
  rcases boundary_lower_bound M r hZ with ⟨c_lb, hc_lb, hbound⟩
  have h1b : 0 < 1 - M.b := by linarith [M.hb_lt]
  have hcpos : 0 < M.c := M.hc_pos
  set C := 1 + M.c / (1 - M.b)
  have hC : 0 < C := by positivity
  refine ⟨c_lb / C ^ 2, by positivity, 1, fun k hk => ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have h1le : (1 : ℝ) ≤ (k : ℝ) ^ (1 - M.b) := Real.one_le_rpow hk1 h1b.le
  have hG : 1 + Gamma M k ≤ C * (k : ℝ) ^ (1 - M.b) := by
    have hgle := Gamma_le M k
    dsimp only [C]; nlinarith
  have hG0 : 0 < 1 + Gamma M k := by linarith [Gamma_nonneg M k]
  have hGsq : (1 + Gamma M k) ^ 2 ≤ C ^ 2 * ((k : ℝ) ^ (1 - M.b)) ^ 2 := by
    rw [← mul_pow]
    exact sq_le_sq' (by linarith [mul_pos hC (Real.rpow_pos_of_pos hkpos (1 - M.b))]) hG
  have hrpow_sq : ((k : ℝ) ^ (1 - M.b)) ^ 2 = (k : ℝ) ^ (2 * (1 - M.b)) := by
    rw [← Real.rpow_natCast ((k : ℝ) ^ (1 - M.b)) 2, ← Real.rpow_mul hkpos.le]
    congr 1; push_cast; ring
  have hneg_pow : (k : ℝ) ^ (-(2 * (1 - M.b))) = ((k : ℝ) ^ (2 * (1 - M.b)))⁻¹ :=
    Real.rpow_neg hkpos.le (2 * (1 - M.b))
  have hpow_pos : 0 < (k : ℝ) ^ (2 * (1 - M.b)) := Real.rpow_pos_of_pos hkpos _
  calc (c_lb / C ^ 2) * (k : ℝ) ^ (-(2 * (1 - M.b)))
      = c_lb / (C ^ 2 * ((k : ℝ) ^ (1 - M.b)) ^ 2) := by
          rw [hneg_pow, hrpow_sq]
          field_simp [hC.ne', hpow_pos.ne']
    _ ≤ c_lb / (1 + Gamma M k) ^ 2 :=
          div_le_div_of_nonneg_left hc_lb.le (sq_pos_of_pos hG0) hGsq
    _ ≤ rowZeroErr M r k := hbound k

-- ============================================================================
-- Section 5: Maximal Azuma-Hoeffding & High-Probability Localization (Prop 2)
-- ============================================================================

def xiSum (M : TabularInstance nX nA) (m : ℕ) : ∀ {n : ℕ}, m ≤ n → Path nX nA n → ℝ
  | 0, _, _ => 0
  | n + 1, hmn, p =>
      if h : m = n + 1 then 0
      else xiSum M m (Nat.lt_succ_iff.mp (lt_of_le_of_ne hmn h)) p.1 +
        xiStep M n (phiAt M p.1) p.2

lemma xiSum_self (M : TabularInstance nX nA) (m : ℕ) (p : Path nX nA m) :
    xiSum M m le_rfl p = 0 := by
  cases m with
  | zero => simp [xiSum]
  | succ m => simp [xiSum]

lemma xiSum_step (M : TabularInstance nX nA) {m n : ℕ} (hmn : m ≤ n)
    (h : Path nX nA n) (ω : StepOutcome nX nA) :
    xiSum M m (Nat.le_succ_of_le hmn) (h, ω) =
      xiSum M m hmn h + xiStep M n (phiAt M h) ω := by
  have hne : m ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hmn)
  simp [xiSum, hne]

lemma xiSum_add (M : TabularInstance nX nA) {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k)
    (p : Path nX nA k) :
    xiSum M m (le_trans hmn hnk) p =
      xiSum M m hmn (prefixPath hnk p) + xiSum M n hnk p := by
  induction k with
  | zero =>
      have hn : n = 0 := Nat.le_zero.mp hnk
      subst hn
      have hm : m = 0 := Nat.le_zero.mp hmn
      subst hm
      simp [xiSum]
  | succ k ih =>
      rcases eq_or_lt_of_le hnk with rfl | hlt
      · rw [prefixPath_self, xiSum_self, add_zero]
      · have hnk' : n ≤ k := Nat.lt_succ_iff.mp hlt
        have hmk' : m ≤ k := le_trans hmn hnk'
        rcases p with ⟨h, ω⟩
        rw [xiSum_step M hmk' h ω, xiSum_step M hnk' h ω, prefixPath_step hnk' h ω, ih hnk' h]
        ring

-- Telescoping global KL drift along a path
lemma LGlobal_telescope (M : TabularInstance nX nA) {m n : ℕ} (hmn : m ≤ n)
    (p : Path nX nA n) :
    LGlobal M (phiAt M p) - LGlobal M (phiAt M (prefixPath hmn p)) ≤
      -(1 - (qGamma M) ^ 3) *
        (∑ j ∈ Finset.Ico m n,
          if hjn : j ≤ n then
            stepSize M j *
              ∑ r : Row nX nA, rowWeight M r *
                rowL2Sq (softmax (phiAt M (prefixPath hjn p) r)) (muStar M r)
          else 0) +
      totalWeight M * (∑ j ∈ Finset.Ico m n, (stepSize M j) ^ 2) +
      xiSum M m hmn p := by
  induction n with
  | zero =>
      have hm : m = 0 := Nat.le_zero.mp hmn
      subst hm
      simp [prefixPath_self, xiSum_self]
  | succ n ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · simp [prefixPath_self, xiSum_self]
      · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
        rcases p with ⟨h, ω⟩
        rw [prefixPath_step hmn' h ω, xiSum_step M hmn' h ω,
          Finset.sum_Ico_succ_top hmn', Finset.sum_Ico_succ_top hmn']
        have hih := ih hmn' h
        have hdrift := LGlobal_one_step_drift M n (phiAt M h) ω
        have hsum_eq : ∑ j ∈ Finset.Ico m n,
            (if hjn : j ≤ n + 1 then
              stepSize M j * ∑ r : Row nX nA, rowWeight M r *
                rowL2Sq (softmax (phiAt M (prefixPath hjn (h, ω)) r)) (muStar M r)
             else 0) =
            ∑ j ∈ Finset.Ico m n,
              (if hjn : j ≤ n then
                stepSize M j * ∑ r : Row nX nA, rowWeight M r *
                  rowL2Sq (softmax (phiAt M (prefixPath hjn h) r)) (muStar M r)
               else 0) := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjn : j ≤ n := le_of_lt (Finset.mem_Ico.mp hj).2
          have hjn1 : j ≤ n + 1 := Nat.le_succ_of_le hjn
          simp only [hjn, hjn1, ↓reduceDIte]
          rw [prefixPath_step hjn h ω]
        have htop : (if hnn : n ≤ n + 1 then
            stepSize M n * ∑ r : Row nX nA, rowWeight M r *
              rowL2Sq (softmax (phiAt M (prefixPath hnn (h, ω)) r)) (muStar M r)
            else 0) =
            stepSize M n * ∑ r : Row nX nA, rowWeight M r *
              rowL2Sq (softmax (phiAt M h r)) (muStar M r) := by
          have hnn : n ≤ n + 1 := Nat.le_succ n
          simp only [hnn, ↓reduceDIte]
          rw [prefixPath_step le_rfl h ω, prefixPath_self]
        rw [hsum_eq, htop]
        change LGlobal M (stepUpdate M n (phiAt M h) ω) - LGlobal M (phiAt M (prefixPath hmn' h)) ≤ _
        linarith

lemma LGlobal_telescope_simple (M : TabularInstance nX nA) {m n : ℕ} (hmn : m ≤ n)
    (p : Path nX nA n) :
    LGlobal M (phiAt M p) ≤
      LGlobal M (phiAt M (prefixPath hmn p)) +
        totalWeight M * (∑ j ∈ Finset.Ico m n, (stepSize M j) ^ 2) +
        xiSum M m hmn p := by
  have h := LGlobal_telescope M hmn p
  have hnonneg : 0 ≤ (1 - (qGamma M) ^ 3) *
      ∑ j ∈ Finset.Ico m n,
        if hjn : j ≤ n then
          stepSize M j * ∑ r : Row nX nA, rowWeight M r *
            rowL2Sq (softmax (phiAt M (prefixPath hjn p) r)) (muStar M r)
        else 0 := by
    refine mul_nonneg (one_sub_qGamma_cube_pos M).le (Finset.sum_nonneg (fun j _ => ?_))
    split_ifs
    · exact mul_nonneg (stepSize_nonneg M j)
        (Finset.sum_nonneg (fun r _ => mul_nonneg (rowWeight_pos M r).le
          (Finset.sum_nonneg (fun y _ => sq_nonneg _))))
    · exact le_rfl
  linarith

-- Maximal Azuma-Hoeffding via stopped exponential supermartingale

def hitMax (M : TabularInstance nX nA) (sgn : ℝ) (m : ℕ) (lam : ℝ)
    {n : ℕ} (_ : m ≤ n) (p : Path nX nA n) : Prop :=
  ∃ j : ℕ, ∃ hmj : m ≤ j, ∃ hjn : j ≤ n, lam ≤ sgn * xiSum M m hmj (prefixPath hjn p)

lemma hitMax_self_false (M : TabularInstance nX nA) (sgn : ℝ) (m : ℕ) {lam : ℝ}
    (hlam : 0 < lam) (p : Path nX nA m) :
    ¬ hitMax M sgn m lam le_rfl p := by
  rintro ⟨j, hmj, hjm, hle⟩
  have hj : j = m := le_antisymm hjm hmj
  subst hj
  rw [prefixPath_self, xiSum_self, mul_zero] at hle
  linarith

lemma hitMax_step_iff (M : TabularInstance nX nA) (sgn : ℝ) (m : ℕ) (lam : ℝ)
    {n : ℕ} (hmn : m ≤ n) (h : Path nX nA n) (ω : StepOutcome nX nA) :
    hitMax M sgn m lam (Nat.le_succ_of_le hmn) (h, ω) ↔
      hitMax M sgn m lam hmn h ∨
        lam ≤ sgn * xiSum M m (Nat.le_succ_of_le hmn) (h, ω) := by
  constructor
  · rintro ⟨j, hmj, hjn1, hle⟩
    rcases eq_or_lt_of_le hjn1 with rfl | hlt
    · right; simpa [prefixPath_self] using hle
    · left
      have hjn : j ≤ n := Nat.lt_succ_iff.mp hlt
      rw [prefixPath_step hjn h ω] at hle
      exact ⟨j, hmj, hjn, hle⟩
  · rintro (⟨j, hmj, hjn, hle⟩ | hle)
    · refine ⟨j, hmj, Nat.le_succ_of_le hjn, ?_⟩
      rw [prefixPath_step hjn h ω]
      exact hle
    · refine ⟨n + 1, Nat.le_succ_of_le hmn, le_rfl, ?_⟩
      simpa [prefixPath_self] using hle

def stoppedExp (M : TabularInstance nX nA) (sgn : ℝ) (m : ℕ) (lam θ : ℝ) :
    ∀ {n : ℕ}, m ≤ n → Path nX nA n → ℝ
  | 0, _, _ => 1
  | n + 1, hmn, p =>
      if h : m = n + 1 then 1
      else
        let hmn' : m ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne hmn h)
        letI : Decidable (hitMax M sgn m lam hmn' p.1) := Classical.propDecidable _
        if hitMax M sgn m lam hmn' p.1 then
          stoppedExp M sgn m lam θ hmn' p.1
        else
          stoppedExp M sgn m lam θ hmn' p.1 *
            Real.exp (θ * (sgn * xiStep M n (phiAt M p.1) p.2) -
              θ ^ 2 * (2 * totalWeight M * stepSize M n) ^ 2 / 2)

lemma stoppedExp_self (M : TabularInstance nX nA) (sgn : ℝ) (m : ℕ) (lam θ : ℝ)
    (p : Path nX nA m) :
    stoppedExp M sgn m lam θ le_rfl p = 1 := by
  cases m with
  | zero => simp [stoppedExp]
  | succ m => simp [stoppedExp]

lemma stoppedExp_step (M : TabularInstance nX nA) (sgn : ℝ) (m : ℕ) (lam θ : ℝ)
    {n : ℕ} (hmn : m ≤ n) (h : Path nX nA n) (ω : StepOutcome nX nA) :
    stoppedExp M sgn m lam θ (Nat.le_succ_of_le hmn) (h, ω) =
      (letI : Decidable (hitMax M sgn m lam hmn h) := Classical.propDecidable _
       if hitMax M sgn m lam hmn h then
         stoppedExp M sgn m lam θ hmn h
       else
         stoppedExp M sgn m lam θ hmn h *
           Real.exp (θ * (sgn * xiStep M n (phiAt M h) ω) -
             θ ^ 2 * (2 * totalWeight M * stepSize M n) ^ 2 / 2)) := by
  have hne : m ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hmn)
  simp [stoppedExp, hne]

lemma stoppedExp_nonneg (M : TabularInstance nX nA) (sgn : ℝ) (m : ℕ) (lam θ : ℝ) :
    ∀ {n : ℕ} (hmn : m ≤ n) (p : Path nX nA n), 0 ≤ stoppedExp M sgn m lam θ hmn p := by
  intro n
  induction n with
  | zero => intro _ _; simp [stoppedExp]
  | succ n ih =>
      intro hmn p
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · rw [stoppedExp_self]; norm_num
      · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
        rcases p with ⟨h, ω⟩
        rw [stoppedExp_step M sgn m lam θ hmn' h ω]
        classical
        split_ifs
        · exact ih hmn' h
        · exact mul_nonneg (ih hmn' h) (Real.exp_pos _).le

lemma expAt_stoppedExp_le_one (M : TabularInstance nX nA) {sgn : ℝ} (hsgn : |sgn| ≤ 1)
    (m : ℕ) (lam : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ {n : ℕ} (hmn : m ≤ n), expAt M n (stoppedExp M sgn m lam θ hmn) ≤ 1 := by
  intro n
  induction n with
  | zero =>
      intro hmn
      have hm : m = 0 := Nat.le_zero.mp hmn
      subst hm
      have h1 : stoppedExp M sgn 0 lam θ hmn = fun _ => 1 := funext (stoppedExp_self M sgn 0 lam θ)
      rw [h1, expAt_const]
  | succ n ih =>
      intro hmn
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · have h1 : stoppedExp M sgn (n + 1) lam θ le_rfl = fun _ => 1 :=
          funext (stoppedExp_self M sgn (n + 1) lam θ)
        rw [h1, expAt_const]
      · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
        rw [expAt_step]
        have hstep : ∀ h : Path nX nA n,
            condExp M (phiAt M h) (fun ω => stoppedExp M sgn m lam θ hmn (h, ω)) ≤
              stoppedExp M sgn m lam θ hmn' h := by
          intro h
          have hrew : (fun ω => stoppedExp M sgn m lam θ hmn (h, ω)) =
              fun ω =>
                letI : Decidable (hitMax M sgn m lam hmn' h) := Classical.propDecidable _
                if hitMax M sgn m lam hmn' h then stoppedExp M sgn m lam θ hmn' h
                else stoppedExp M sgn m lam θ hmn' h *
                  Real.exp (θ * (sgn * xiStep M n (phiAt M h) ω) -
                    θ ^ 2 * (2 * totalWeight M * stepSize M n) ^ 2 / 2) := by
            funext ω; exact stoppedExp_step M sgn m lam θ hmn' h ω
          rw [hrew]
          by_cases hhit : hitMax M sgn m lam hmn' h
          · simp only [hhit, ↓reduceIte, condExp_const, le_rfl]
          · simp only [hhit, ↓reduceIte]
            set B := 2 * totalWeight M * stepSize M n
            have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) (totalWeight_pos M).le) (stepSize_nonneg M n)
            have hpull : (fun ω => stoppedExp M sgn m lam θ hmn' h *
                Real.exp (θ * (sgn * xiStep M n (phiAt M h) ω) - θ ^ 2 * B ^ 2 / 2)) =
                fun ω => (stoppedExp M sgn m lam θ hmn' h * Real.exp (-(θ ^ 2 * B ^ 2 / 2))) *
                  Real.exp (θ * (sgn * xiStep M n (phiAt M h) ω)) := by
              funext ω
              rw [sub_eq_add_neg, Real.exp_add]; ring
            rw [hpull, condExp_const_mul]
            have hmean : ∑ ω : StepOutcome nX nA, stepProb M (phiAt M h) ω *
                (sgn * xiStep M n (phiAt M h) ω) = 0 := by
              change condExp M (phiAt M h) (fun ω => sgn * xiStep M n (phiAt M h) ω) = 0
              rw [condExp_const_mul, condExp_xiStep, mul_zero]
            have hbnd : ∀ ω ∈ (Finset.univ : Finset (StepOutcome nX nA)),
                0 < stepProb M (phiAt M h) ω → |sgn * xiStep M n (phiAt M h) ω| ≤ B := by
              intro ω _ _
              rw [abs_mul]
              have h1 := abs_xiStep_le M n (phiAt M h) ω
              calc |sgn| * |xiStep M n (phiAt M h) ω|
                  ≤ 1 * |xiStep M n (phiAt M h) ω| :=
                    mul_le_mul_of_nonneg_right hsgn (abs_nonneg _)
                _ = |xiStep M n (phiAt M h) ω| := one_mul _
                _ ≤ B := h1
            have hhoef := hoeffding_finset Finset.univ (stepProb M (phiAt M h))
              (fun ω => sgn * xiStep M n (phiAt M h) ω)
              (fun ω _ => stepProb_nonneg M (phiAt M h) ω) (stepProb_sum M (phiAt M h))
              hmean hB0 hbnd hθ
            have hfac0 : 0 ≤ stoppedExp M sgn m lam θ hmn' h * Real.exp (-(θ ^ 2 * B ^ 2 / 2)) :=
              mul_nonneg (stoppedExp_nonneg M sgn m lam θ hmn' h) (Real.exp_pos _).le
            calc (stoppedExp M sgn m lam θ hmn' h * Real.exp (-(θ ^ 2 * B ^ 2 / 2))) *
                    condExp M (phiAt M h) (fun ω => Real.exp (θ * (sgn * xiStep M n (phiAt M h) ω)))
                ≤ (stoppedExp M sgn m lam θ hmn' h * Real.exp (-(θ ^ 2 * B ^ 2 / 2))) *
                    Real.exp (θ ^ 2 * B ^ 2 / 2) := mul_le_mul_of_nonneg_left hhoef hfac0
              _ = stoppedExp M sgn m lam θ hmn' h := by
                  rw [mul_assoc, ← Real.exp_add]; simp
        exact le_trans (expAt_mono M n (fun h _ => hstep h)) (ih hmn')

lemma stoppedExp_eq_of_not_hitMax (M : TabularInstance nX nA) (sgn : ℝ) (m : ℕ) (lam θ : ℝ) :
    ∀ {n : ℕ} (hmn : m ≤ n) (p : Path nX nA n),
      ¬ hitMax M sgn m lam hmn p →
        stoppedExp M sgn m lam θ hmn p =
          Real.exp (θ * (sgn * xiSum M m hmn p) -
            (θ ^ 2 / 2) * ∑ j ∈ Finset.Ico m n, (2 * totalWeight M * stepSize M j) ^ 2) := by
  intro n
  induction n with
  | zero =>
      intro hmn p _
      have hm : m = 0 := Nat.le_zero.mp hmn
      subst hm
      simp [stoppedExp_self, xiSum_self]
  | succ n ih =>
      intro hmn p hnot
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · simp [stoppedExp_self, xiSum_self]
      · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
        rcases p with ⟨h, ω⟩
        have hnot' : ¬ hitMax M sgn m lam hmn' h := fun hh =>
          hnot ((hitMax_step_iff M sgn m lam hmn' h ω).mpr (Or.inl hh))
        rw [stoppedExp_step M sgn m lam θ hmn' h ω]
        classical
        simp only [hnot', ↓reduceIte]
        rw [ih hmn' h hnot', ← Real.exp_add, xiSum_step M hmn' h ω, Finset.sum_Ico_succ_top hmn']
        congr 1; ring

lemma stoppedExp_ge_of_hitMax (M : TabularInstance nX nA) (sgn : ℝ) (m : ℕ)
    {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 ≤ θ) :
    ∀ {n : ℕ} (hmn : m ≤ n) (p : Path nX nA n),
      hitMax M sgn m lam hmn p →
        Real.exp (θ * lam -
          (θ ^ 2 / 2) * ∑ j ∈ Finset.Ico m n, (2 * totalWeight M * stepSize M j) ^ 2) ≤
          stoppedExp M sgn m lam θ hmn p := by
  intro n
  induction n with
  | zero =>
      intro hmn p hhit
      have hm : m = 0 := Nat.le_zero.mp hmn
      subst hm
      exact absurd hhit (hitMax_self_false M sgn 0 hlam p)
  | succ n ih =>
      intro hmn p hhit
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact absurd hhit (hitMax_self_false M sgn (n + 1) hlam p)
      · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
        rcases p with ⟨h, ω⟩
        rw [stoppedExp_step M sgn m lam θ hmn' h ω]
        classical
        by_cases hhit' : hitMax M sgn m lam hmn' h
        · simp only [hhit', ↓reduceIte]
          have hih := ih hmn' h hhit'
          have hle_exp : Real.exp (θ * lam - (θ ^ 2 / 2) *
              ∑ j ∈ Finset.Ico m (n + 1), (2 * totalWeight M * stepSize M j) ^ 2) ≤
              Real.exp (θ * lam - (θ ^ 2 / 2) *
                ∑ j ∈ Finset.Ico m n, (2 * totalWeight M * stepSize M j) ^ 2) := by
            apply Real.exp_le_exp.mpr
            rw [Finset.sum_Ico_succ_top hmn']
            have hterm0 : 0 ≤ (θ ^ 2 / 2) * (2 * totalWeight M * stepSize M n) ^ 2 := by positivity
            linarith
          exact le_trans hle_exp hih
        · simp only [hhit', ↓reduceIte]
          have hnow : lam ≤ sgn * xiSum M m hmn (h, ω) :=
            ((hitMax_step_iff M sgn m lam hmn' h ω).mp hhit).resolve_left hhit'
          rw [stoppedExp_eq_of_not_hitMax M sgn m lam θ hmn' h hhit', ← Real.exp_add]
          have heq : θ * (sgn * xiSum M m hmn' h) -
              θ ^ 2 / 2 * ∑ j ∈ Finset.Ico m n, (2 * totalWeight M * stepSize M j) ^ 2 +
              (θ * (sgn * xiStep M n (phiAt M h) ω) -
                θ ^ 2 * (2 * totalWeight M * stepSize M n) ^ 2 / 2) =
              θ * (sgn * xiSum M m hmn (h, ω)) -
              θ ^ 2 / 2 * ∑ j ∈ Finset.Ico m (n + 1), (2 * totalWeight M * stepSize M j) ^ 2 := by
            rw [xiSum_step M hmn' h ω, Finset.sum_Ico_succ_top hmn']; ring
          rw [heq]
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_left hnow hθ]

lemma maximal_azuma_xi (M : TabularInstance nX nA) {sgn : ℝ} (hsgn : |sgn| ≤ 1)
    {m K : ℕ} (hmK : m ≤ K) {lam V : ℝ} (hlam : 0 < lam) (hV : 0 < V)
    (hV_ge : ∑ j ∈ Finset.Ico m K, (stepSize M j) ^ 2 ≤ V) :
    probAt M K (hitMax M sgn m lam hmK) ≤
      Real.exp (-(lam ^ 2) / (8 * (totalWeight M) ^ 2 * V)) := by
  set Vtot := 4 * (totalWeight M) ^ 2 * V
  have hVtot : 0 < Vtot := mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (totalWeight_pos M))) hV
  set θ := lam / Vtot
  have hθ : 0 < θ := div_pos hlam hVtot
  have hsum_le : ∑ j ∈ Finset.Ico m K, (2 * totalWeight M * stepSize M j) ^ 2 ≤ Vtot := by
    have hrw : ∑ j ∈ Finset.Ico m K, (2 * totalWeight M * stepSize M j) ^ 2 =
        4 * (totalWeight M) ^ 2 * ∑ j ∈ Finset.Ico m K, (stepSize M j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hrw]
    exact mul_le_mul_of_nonneg_left hV_ge (by positivity)
  set a := Real.exp (θ * lam - (θ ^ 2 / 2) * Vtot)
  have ha : 0 < a := Real.exp_pos _
  have hsub : ∀ p : Path nX nA K, 0 < pathProb M p →
      hitMax M sgn m lam hmK p → a ≤ stoppedExp M sgn m lam θ hmK p := by
    intro p _ hhit
    have hge := stoppedExp_ge_of_hitMax M sgn m hlam hθ.le hmK p hhit
    have hle : a ≤ Real.exp (θ * lam -
        (θ ^ 2 / 2) * ∑ j ∈ Finset.Ico m K, (2 * totalWeight M * stepSize M j) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hfac : 0 ≤ θ ^ 2 / 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsum_le hfac]
    exact le_trans hle hge
  have hprob_le : probAt M K (hitMax M sgn m lam hmK) ≤ 1 / a := by
    calc probAt M K (hitMax M sgn m lam hmK)
        ≤ probAt M K (fun p => a ≤ stoppedExp M sgn m lam θ hmK p) := probAt_mono M K hsub
      _ ≤ expAt M K (stoppedExp M sgn m lam θ hmK) / a :=
          markov_ge M K (fun p _ => stoppedExp_nonneg M sgn m lam θ hmK p) ha
      _ ≤ 1 / a := div_le_div_of_nonneg_right (expAt_stoppedExp_le_one M hsgn m lam hθ.le hmK) ha.le
  have h1a : 1 / a = Real.exp (-(lam ^ 2) / (8 * (totalWeight M) ^ 2 * V)) := by
    dsimp only [a]
    rw [one_div, ← Real.exp_neg]
    congr 1
    dsimp only [θ, Vtot]
    field_simp [(totalWeight_pos M).ne', hV.ne']
    ring
  rwa [h1a] at hprob_le

-- Reverse KL-to-L2 bound on a level set of LGlobal
lemma kl_levelset_L2_lower (M : TabularInstance nX nA) (φ : Logits nX nA)
    {Lmax : ℝ} (hL : LGlobal M φ ≤ Lmax) :
    let ρ := Real.exp (-(Lmax + Real.log (nX : ℝ)) / pMin M)
    (ρ ^ 2 / ((nX : ℝ) * totalWeight M)) * (LGlobal M φ) ^ 2 ≤
      ∑ r : Row nX nA, rowWeight M r * rowL2Sq (softmax (φ r)) (muStar M r) := by
  intro ρ
  have hρ : 0 < ρ := Real.exp_pos _
  have hpmin : 0 < pMin M := pMin_pos M
  have hnX : (0 : ℝ) < (nX : ℝ) := Nat.cast_pos.mpr M.hnX
  have hW : 0 < totalWeight M := totalWeight_pos M
  -- Every positive-support entry satisfies softmax (φ r) j ≥ ρ
  have hentry_ge : ∀ r : Row nX nA, ∀ j ∈ suppSet M r, ρ ≤ softmax (φ r) j := by
    intro r j hj
    have hkl_r : klRow M r (φ r) ≤ Lmax := by
      have hle : rowWeight M r * klRow M r (φ r) ≤ LGlobal M φ :=
        Finset.single_le_sum (fun r' _ => mul_nonneg (rowWeight_pos M r').le
          (klRow_nonneg M r' (φ r'))) (Finset.mem_univ r)
      nlinarith [rowWeight_ge_one M r, klRow_nonneg M r (φ r)]
    have hkl_split : ∑ i ∈ suppSet M r, muStar M r i * Real.log (1 / softmax (φ r) i) =
        klRow M r (φ r) + ∑ i ∈ suppSet M r, muStar M r i * Real.log (1 / muStar M r i) := by
      unfold klRow
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hmi : 0 < muStar M r i := (mem_suppSet_iff M r i).mp hi
      have hsi : 0 < softmax (φ r) i := softmax_pos M.hnX (φ r) i
      rw [Real.log_div one_ne_zero hsi.ne', Real.log_div hmi.ne' hsi.ne',
        Real.log_div one_ne_zero hmi.ne', Real.log_one]
      ring
    have hsingle : muStar M r j * Real.log (1 / softmax (φ r) j) ≤
        ∑ i ∈ suppSet M r, muStar M r i * Real.log (1 / softmax (φ r) i) :=
      Finset.single_le_sum (fun i hi => by
        have hsi := softmax_pos M.hnX (φ r) i
        have hsi1 := softmax_le_one M.hnX (φ r) i
        exact mul_nonneg (muStar_nonneg M r i) (Real.log_nonneg ((one_le_div hsi).mpr hsi1))) hj
    have hmj : 0 < muStar M r j := (mem_suppSet_iff M r j).mp hj
    have hsj : 0 < softmax (φ r) j := softmax_pos M.hnX (φ r) j
    have hsj1 : softmax (φ r) j ≤ 1 := softmax_le_one M.hnX (φ r) j
    have hlog0 : 0 ≤ Real.log (1 / softmax (φ r) j) := Real.log_nonneg ((one_le_div hsj).mpr hsj1)
    have hbound : pMin M * Real.log (1 / softmax (φ r) j) ≤ Lmax + Real.log (nX : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right (pMin_le M hmj) hlog0
      linarith [entropy_le_log_card M r]
    rw [Real.log_div one_ne_zero hsj.ne', Real.log_one, zero_sub] at hbound
    rw [← Real.exp_log hsj]
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ hpmin]
    linarith
  -- Rowwise bound: (klRow M r (φ r))^2 ≤ (nX / ρ^2) * rowL2Sq
  have hrow_sq : ∀ r : Row nX nA,
      (klRow M r (φ r)) ^ 2 ≤ ((nX : ℝ) / ρ ^ 2) * rowL2Sq (softmax (φ r)) (muStar M r) := by
    intro r
    have hlin : klRow M r (φ r) ≤ (1 / ρ) * ∑ j : Fin nX, |softmax (φ r) j - muStar M r j| := by
      unfold klRow
      calc ∑ j ∈ suppSet M r, muStar M r j * Real.log (muStar M r j / softmax (φ r) j)
          ≤ ∑ j ∈ suppSet M r, (1 / ρ) * |softmax (φ r) j - muStar M r j| := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            have hmj : 0 < muStar M r j := (mem_suppSet_iff M r j).mp hj
            have hmj1 : muStar M r j ≤ 1 := muStar_le_one M r j
            have hsj : 0 < softmax (φ r) j := softmax_pos M.hnX (φ r) j
            have hlog : Real.log (muStar M r j / softmax (φ r) j) ≤
                (muStar M r j - softmax (φ r) j) / softmax (φ r) j := by
              have h1 := Real.log_le_sub_one_of_pos (div_pos hmj hsj)
              have h2 : muStar M r j / softmax (φ r) j - 1 =
                  (muStar M r j - softmax (φ r) j) / softmax (φ r) j := by field_simp [hsj.ne']
              linarith
            have hdiv_le : (muStar M r j - softmax (φ r) j) / softmax (φ r) j ≤
                (1 / ρ) * |softmax (φ r) j - muStar M r j| := by
              have habs : muStar M r j - softmax (φ r) j ≤ |softmax (φ r) j - muStar M r j| := by
                rw [abs_sub_comm]; exact le_abs_self _
              calc (muStar M r j - softmax (φ r) j) / softmax (φ r) j
                  ≤ |softmax (φ r) j - muStar M r j| / softmax (φ r) j :=
                    div_le_div_of_nonneg_right habs hsj.le
                _ ≤ |softmax (φ r) j - muStar M r j| / ρ :=
                    div_le_div_of_nonneg_left (abs_nonneg _) hρ (hentry_ge r j hj)
                _ = (1 / ρ) * |softmax (φ r) j - muStar M r j| := by ring
            have hmul := mul_le_mul_of_nonneg_left (le_trans hlog hdiv_le) hmj.le
            have hrhs_nonneg : 0 ≤ (1 / ρ) * |softmax (φ r) j - muStar M r j| := by positivity
            calc muStar M r j * Real.log (muStar M r j / softmax (φ r) j)
                ≤ muStar M r j * ((1 / ρ) * |softmax (φ r) j - muStar M r j|) := hmul
              _ ≤ 1 * ((1 / ρ) * |softmax (φ r) j - muStar M r j|) :=
                  mul_le_mul_of_nonneg_right hmj1 hrhs_nonneg
              _ = (1 / ρ) * |softmax (φ r) j - muStar M r j| := one_mul _
        _ ≤ ∑ j : Fin nX, (1 / ρ) * |softmax (φ r) j - muStar M r j| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun j _ _ => by positivity)
        _ = (1 / ρ) * ∑ j : Fin nX, |softmax (φ r) j - muStar M r j| := (Finset.mul_sum _ _ _).symm
    have hsum_abs0 : 0 ≤ (1 / ρ) * ∑ j : Fin nX, |softmax (φ r) j - muStar M r j| :=
      mul_nonneg (by positivity) (Finset.sum_nonneg (fun j _ => abs_nonneg _))
    have hsq1 : (klRow M r (φ r)) ^ 2 ≤
        ((1 / ρ) * ∑ j : Fin nX, |softmax (φ r) j - muStar M r j|) ^ 2 :=
      sq_le_sq' (by linarith [klRow_nonneg M r (φ r)]) hlin
    have hcs := sum_sq_le_card_mul_sum_sq (Finset.univ : Finset (Fin nX))
      (fun j => |softmax (φ r) j - muStar M r j|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hcs
    calc (klRow M r (φ r)) ^ 2
        ≤ (1 / ρ) ^ 2 * (∑ j : Fin nX, |softmax (φ r) j - muStar M r j|) ^ 2 := by
          rwa [mul_pow] at hsq1
      _ ≤ (1 / ρ) ^ 2 * ((nX : ℝ) * rowL2Sq (softmax (φ r)) (muStar M r)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((nX : ℝ) / ρ ^ 2) * rowL2Sq (softmax (φ r)) (muStar M r) := by
          rw [div_pow, one_pow]; ring
  have hwcs := weighted_cauchy_schwarz_finset Finset.univ (rowWeight M)
    (fun r => klRow M r (φ r)) (fun r _ => (rowWeight_pos M r).le)
  have hsum_row : ∑ r : Row nX nA, rowWeight M r * (klRow M r (φ r)) ^ 2 ≤
      ((nX : ℝ) / ρ ^ 2) * ∑ r : Row nX nA, rowWeight M r * rowL2Sq (softmax (φ r)) (muStar M r) := by
    calc ∑ r : Row nX nA, rowWeight M r * (klRow M r (φ r)) ^ 2
        ≤ ∑ r : Row nX nA, rowWeight M r * (((nX : ℝ) / ρ ^ 2) * rowL2Sq (softmax (φ r)) (muStar M r)) :=
          Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hrow_sq r) (rowWeight_pos M r).le)
      _ = ((nX : ℝ) / ρ ^ 2) * ∑ r : Row nX nA, rowWeight M r * rowL2Sq (softmax (φ r)) (muStar M r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r _ => by ring)
  have hcomb : (LGlobal M φ) ^ 2 ≤
      totalWeight M * (((nX : ℝ) / ρ ^ 2) *
        ∑ r : Row nX nA, rowWeight M r * rowL2Sq (softmax (φ r)) (muStar M r)) :=
    le_trans hwcs (mul_le_mul_of_nonneg_left hsum_row hW.le)
  have hfac_pos : 0 < ρ ^ 2 / ((nX : ℝ) * totalWeight M) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcomb hfac_pos.le
  have halg : ρ ^ 2 / ((nX : ℝ) * totalWeight M) *
      (totalWeight M * ((nX : ℝ) / ρ ^ 2 *
        ∑ r : Row nX nA, rowWeight M r * rowL2Sq (softmax (φ r)) (muStar M r))) =
      ∑ r : Row nX nA, rowWeight M r * rowL2Sq (softmax (φ r)) (muStar M r) := by
    field_simp [hρ.ne', hnX.ne', hW.ne']
  linarith

-- Proposition 2: Super-polynomial high-probability localization
def BadLocEvent (M : TabularInstance nX nA) (δ : ℝ) (k : ℕ) (p : Path nX nA k) : Prop :=
  ∃ j : ℕ, ∃ hjk : j ≤ k, k / 4 ≤ j ∧
    ∃ r : Row nX nA, δ < rowL1 (muAt M (prefixPath hjk p) r) (muStar M r)

lemma loc_gamma_block_lower (M : TabularInstance nX nA) {k : ℕ} (hk16 : 16 ≤ k) :
    (M.c / 16) * (k : ℝ) ^ (1 - M.b) ≤ ∑ j ∈ Finset.Ico (k / 8) (k / 4), stepSize M j := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 16) hk16)
  have hk1_le_k2 : k / 8 ≤ k / 4 := by omega
  have hk2_le_k : k / 4 ≤ k := by omega
  have hsub := Gamma_sub_ge M hk1_le_k2
  have hGdiff : Gamma M (k / 4) - Gamma M (k / 8) =
      ∑ j ∈ Finset.Ico (k / 8) (k / 4), stepSize M j := by
    unfold Gamma
    have := Finset.sum_range_add_sum_Ico (fun j => stepSize M j) hk1_le_k2
    linarith
  rw [← hGdiff]
  have hcard : (k : ℝ) / 16 ≤ ((k / 4 - k / 8 : ℕ) : ℝ) := by
    have hnat : k ≤ 16 * (k / 4 - k / 8) := by omega
    have hreal : (k : ℝ) ≤ 16 * ((k / 4 - k / 8 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hk2_pos : (0 : ℝ) < ((k / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k / 4)
  have hk2_le_r : ((k / 4 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2_le_k
  have hpow_ge : (k : ℝ) ^ (-M.b) ≤ ((k / 4 : ℕ) : ℝ) ^ (-M.b) :=
    Real.rpow_le_rpow_of_nonpos hk2_pos hk2_le_r (by linarith [M.hb_gt])
  have hcpos := M.hc_pos
  have hcomb_g : M.c * ((k : ℝ) / 16) * (k : ℝ) ^ (-M.b) ≤
      M.c * ((k / 4 - k / 8 : ℕ) : ℝ) * ((k / 4 : ℕ) : ℝ) ^ (-M.b) := by
    have h1 : M.c * ((k : ℝ) / 16) ≤ M.c * ((k / 4 - k / 8 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hcard hcpos.le
    have h3 : 0 ≤ (k : ℝ) ^ (-M.b) := Real.rpow_nonneg hkpos.le _
    exact mul_le_mul h1 hpow_ge h3 (by positivity)
  have hrew_k : (k : ℝ) * (k : ℝ) ^ (-M.b) = (k : ℝ) ^ (1 - M.b) := by
    have heq : (1 : ℝ) + -M.b = 1 - M.b := by ring
    rw [← heq, Real.rpow_one_add' hkpos.le (by linarith [M.hb_lt])]
  have hlhs : (M.c / 16) * (k : ℝ) ^ (1 - M.b) = M.c * ((k : ℝ) / 16) * (k : ℝ) ^ (-M.b) := by
    rw [← hrew_k]; ring
  linarith

lemma loc_exists_small_kl (M : TabularInstance nX nA) {k : ℕ} (hk16 : 16 ≤ k)
    {ε : ℝ} (hε : 0 < ε) (p : Path nX nA k)
    (hL_le : ∀ n (hn : n ≤ k), LGlobal M (phiAt M (prefixPath hn p)) ≤
      CL M + ((1 - M.b) / 4) * pMin M * Real.log (k : ℝ))
    (hxi_12 : xiSum M (k / 8) (by omega : k / 8 ≤ k / 4) (prefixPath (by omega : k / 4 ≤ k) p) < ε / 4)
    (htail_lt : totalWeight M * (∑ j ∈ Finset.Ico (k / 8) k, (stepSize M j) ^ 2) < ε / 4)
    (hD_big : CL M + ((1 - M.b) / 4) * pMin M * Real.log (k : ℝ) + ε / 2 <
      (1 - (qGamma M) ^ 3) *
        ((Real.exp (-(CL M + Real.log (nX : ℝ)) / pMin M)) ^ 2 / ((nX : ℝ) * totalWeight M)) *
        (ε ^ 2 / 4) * (M.c / 16) * (k : ℝ) ^ (2 * ((1 - M.b) / 4))) :
    ∃ j : ℕ, ∃ hjk : j ≤ k, k / 8 ≤ j ∧ j < k / 4 ∧
      LGlobal M (phiAt M (prefixPath hjk p)) < ε / 2 := by
  by_contra hall
  push_neg at hall
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 16) hk16)
  have hk1_le_k2 : k / 8 ≤ k / 4 := by omega
  have hk2_le_k : k / 4 ≤ k := by omega
  have hk1_le_k : k / 8 ≤ k := le_trans hk1_le_k2 hk2_le_k
  have hpmin : 0 < pMin M := pMin_pos M
  have hW : 0 < totalWeight M := totalWeight_pos M
  have hnX : (0 : ℝ) < (nX : ℝ) := Nat.cast_pos.mpr M.hnX
  let η : ℝ := (1 - M.b) / 4
  let Lmax : ℝ := CL M + η * pMin M * Real.log (k : ℝ)
  let c_rho : ℝ := Real.exp (-(CL M + Real.log (nX : ℝ)) / pMin M)
  have hc_rho : 0 < c_rho := Real.exp_pos _
  have htel := LGlobal_telescope M hk1_le_k2 (prefixPath hk2_le_k p)
  have hL_k1 : LGlobal M (phiAt M (prefixPath hk1_le_k2 (prefixPath hk2_le_k p))) ≤ Lmax := by
    rw [prefixPath_trans hk1_le_k2 hk2_le_k p]
    exact hL_le (k / 8) hk1_le_k
  have hL_k2_nonneg : 0 ≤ LGlobal M (phiAt M (prefixPath hk2_le_k p)) := LGlobal_nonneg M _
  have htail_k12 : totalWeight M * ∑ j ∈ Finset.Ico (k / 8) (k / 4), (stepSize M j) ^ 2 ≤
      totalWeight M * ∑ j ∈ Finset.Ico (k / 8) k, (stepSize M j) ^ 2 :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hk2_le_k)
        (fun j _ _ => sq_nonneg _)) hW.le
  have hρ_eq : Real.exp (-(Lmax + Real.log (nX : ℝ)) / pMin M) = c_rho * (k : ℝ) ^ (-η) := by
    change Real.exp (-(CL M + η * pMin M * Real.log (k : ℝ) + Real.log (nX : ℝ)) / pMin M) =
      Real.exp (-(CL M + Real.log (nX : ℝ)) / pMin M) * (k : ℝ) ^ (-η)
    rw [Real.rpow_def_of_pos hkpos, ← Real.exp_add]
    congr 1
    field_simp [hpmin.ne']
    ring
  have hterm_ge : ∀ j ∈ Finset.Ico (k / 8) (k / 4),
      (c_rho ^ 2 * (k : ℝ) ^ (-(2 * η)) / ((nX : ℝ) * totalWeight M)) * (ε ^ 2 / 4) * stepSize M j ≤
        if hjn : j ≤ k / 4 then
          stepSize M j * ∑ r : Row nX nA, rowWeight M r *
            rowL2Sq (softmax (phiAt M (prefixPath hjn (prefixPath hk2_le_k p)) r)) (muStar M r)
        else 0 := by
    intro j hj
    have hj1 : k / 8 ≤ j := (Finset.mem_Ico.mp hj).1
    have hj2 : j < k / 4 := (Finset.mem_Ico.mp hj).2
    have hjn : j ≤ k / 4 := le_of_lt hj2
    have hjk : j ≤ k := le_trans hjn hk2_le_k
    simp only [hjn, ↓reduceDIte]
    rw [prefixPath_trans hjn hk2_le_k p]
    have hL_ge : ε / 2 ≤ LGlobal M (phiAt M (prefixPath hjk p)) := hall j hjk hj1 hj2
    have hrev := kl_levelset_L2_lower M (phiAt M (prefixPath hjk p)) (hL_le j hjk)
    dsimp only at hrev
    change (Real.exp (-(Lmax + Real.log (nX : ℝ)) / pMin M)) ^ 2 / ((nX : ℝ) * totalWeight M) *
      (LGlobal M (phiAt M (prefixPath hjk p))) ^ 2 ≤ _ at hrev
    rw [hρ_eq] at hrev
    have hsq_k : (c_rho * (k : ℝ) ^ (-η)) ^ 2 = c_rho ^ 2 * (k : ℝ) ^ (-(2 * η)) := by
      rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ (-η)) 2, ← Real.rpow_mul hkpos.le]
      congr 2; push_cast; ring
    rw [hsq_k] at hrev
    have hLsq : ε ^ 2 / 4 ≤ (LGlobal M (phiAt M (prefixPath hjk p))) ^ 2 := by
      have : (ε / 2) ^ 2 ≤ (LGlobal M (phiAt M (prefixPath hjk p))) ^ 2 :=
        sq_le_sq' (by linarith [LGlobal_nonneg M (phiAt M (prefixPath hjk p))]) hL_ge
      linarith
    have hcoeff0 : 0 ≤ c_rho ^ 2 * (k : ℝ) ^ (-(2 * η)) / ((nX : ℝ) * totalWeight M) := by
      have : 0 < (k : ℝ) ^ (-(2 * η)) := Real.rpow_pos_of_pos hkpos _
      positivity
    have hstep1 := le_trans (mul_le_mul_of_nonneg_left hLsq hcoeff0) hrev
    have hmul := mul_le_mul_of_nonneg_left hstep1 (stepSize_nonneg M j)
    linarith
  have hGamma_12 := loc_gamma_block_lower M hk16
  have hsum_ge := Finset.sum_le_sum hterm_ge
  rw [← Finset.mul_sum] at hsum_ge
  have hfac0 : 0 ≤ (c_rho ^ 2 * (k : ℝ) ^ (-(2 * η)) / ((nX : ℝ) * totalWeight M)) * (ε ^ 2 / 4) := by
    have : 0 < (k : ℝ) ^ (-(2 * η)) := Real.rpow_pos_of_pos hkpos _
    positivity
  have hmul_g := le_trans (mul_le_mul_of_nonneg_left hGamma_12 hfac0) hsum_ge
  have hmul_q := mul_le_mul_of_nonneg_left hmul_g (one_sub_qGamma_cube_pos M).le
  have hpow_comb : (k : ℝ) ^ (-(2 * η)) * (k : ℝ) ^ (1 - M.b) = (k : ℝ) ^ (2 * η) := by
    rw [← Real.rpow_add hkpos]
    congr 1; dsimp only [η]; ring
  have halg : (1 - (qGamma M) ^ 3) *
      ((c_rho ^ 2 * (k : ℝ) ^ (-(2 * η)) / ((nX : ℝ) * totalWeight M)) * (ε ^ 2 / 4) *
        ((M.c / 16) * (k : ℝ) ^ (1 - M.b))) =
      (1 - (qGamma M) ^ 3) * (c_rho ^ 2 / ((nX : ℝ) * totalWeight M)) * (ε ^ 2 / 4) * (M.c / 16) *
        (k : ℝ) ^ (2 * η) := by
    calc (1 - (qGamma M) ^ 3) *
          ((c_rho ^ 2 * (k : ℝ) ^ (-(2 * η)) / ((nX : ℝ) * totalWeight M)) * (ε ^ 2 / 4) *
            ((M.c / 16) * (k : ℝ) ^ (1 - M.b)))
        = (1 - (qGamma M) ^ 3) * (c_rho ^ 2 / ((nX : ℝ) * totalWeight M)) * (ε ^ 2 / 4) * (M.c / 16) *
            ((k : ℝ) ^ (-(2 * η)) * (k : ℝ) ^ (1 - M.b)) := by ring
      _ = _ := by rw [hpow_comb]
  have hdrift_ge : (1 - (qGamma M) ^ 3) * (c_rho ^ 2 / ((nX : ℝ) * totalWeight M)) * (ε ^ 2 / 4) *
      (M.c / 16) * (k : ℝ) ^ (2 * η) ≤
      (1 - (qGamma M) ^ 3) *
        ∑ j ∈ Finset.Ico (k / 8) (k / 4),
          if hjn : j ≤ k / 4 then
            stepSize M j * ∑ r : Row nX nA, rowWeight M r *
              rowL2Sq (softmax (phiAt M (prefixPath hjn (prefixPath hk2_le_k p)) r)) (muStar M r)
          else 0 := by linarith
  change Lmax + ε / 2 < _ at hD_big
  linarith

lemma loc_bad_subset (M : TabularInstance nX nA) {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk16 : 16 ≤ k)
    (htail_lt : totalWeight M * (∑ j ∈ Finset.Ico (k / 8) k, (stepSize M j) ^ 2) < (δ ^ 2 / 2) / 4)
    (hD_big : CL M + ((1 - M.b) / 4) * pMin M * Real.log (k : ℝ) + (δ ^ 2 / 2) / 2 <
      (1 - (qGamma M) ^ 3) *
        ((Real.exp (-(CL M + Real.log (nX : ℝ)) / pMin M)) ^ 2 / ((nX : ℝ) * totalWeight M)) *
        ((δ ^ 2 / 2) ^ 2 / 4) * (M.c / 16) * (k : ℝ) ^ (2 * ((1 - M.b) / 4)))
    (p : Path nX nA k) (hbad : BadLocEvent M δ k p) :
    hitMax M 1 0 (((1 - M.b) / 4) * pMin M * Real.log (k : ℝ)) (Nat.zero_le k) p ∨
      (hitMax M 1 (k / 8) ((δ ^ 2 / 2) / 8) (by omega) p ∨
        hitMax M (-1) (k / 8) ((δ ^ 2 / 2) / 8) (by omega) p) := by
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨hnotE1, hnotE2, hnotE3⟩
  have hε : 0 < δ ^ 2 / 2 := by positivity
  have hW : 0 < totalWeight M := totalWeight_pos M
  have hL_le : ∀ n (hn : n ≤ k), LGlobal M (phiAt M (prefixPath hn p)) ≤
      CL M + ((1 - M.b) / 4) * pMin M * Real.log (k : ℝ) := by
    intro n hn
    have htel := LGlobal_telescope_simple M (Nat.zero_le n) (prefixPath hn p)
    have hxi_lt : xiSum M 0 (Nat.zero_le n) (prefixPath hn p) <
        ((1 - M.b) / 4) * pMin M * Real.log (k : ℝ) := by
      by_contra hge; push_neg at hge
      exact hnotE1 ⟨n, Nat.zero_le n, hn, by simpa using hge⟩
    have h0 : LGlobal M (phiAt M (prefixPath (Nat.zero_le n) (prefixPath hn p))) = LGlobal M M.φ₀ := rfl
    have hA2_le : ∑ j ∈ Finset.Ico 0 n, (stepSize M j) ^ 2 ≤ A2Bound M := by
      rw [Nat.Ico_zero_eq_range]
      exact sum_stepSize_sq_range_le M n
    have hWmul := mul_le_mul_of_nonneg_left hA2_le hW.le
    unfold CL
    linarith
  have hxi_diff : ∀ m n (hkm : k / 8 ≤ m) (hmn : m ≤ n) (hnk : n ≤ k),
      xiSum M m hmn (prefixPath hnk p) < (δ ^ 2 / 2) / 4 := by
    intro m n hkm hmn hnk
    have h1 : xiSum M (k / 8) (le_trans hkm hmn) (prefixPath hnk p) < (δ ^ 2 / 2) / 8 := by
      by_contra hge; push_neg at hge
      exact hnotE2 ⟨n, le_trans hkm hmn, hnk, by simpa using hge⟩
    have h2 : -(xiSum M (k / 8) hkm (prefixPath (le_trans hmn hnk) p)) < (δ ^ 2 / 2) / 8 := by
      by_contra hge; push_neg at hge
      exact hnotE3 ⟨m, hkm, le_trans hmn hnk, by linarith⟩
    have hadd := xiSum_add M hkm hmn (prefixPath hnk p)
    rw [prefixPath_trans hmn hnk p] at hadd
    linarith
  have hxi_12 : xiSum M (k / 8) (by omega : k / 8 ≤ k / 4) (prefixPath (by omega : k / 4 ≤ k) p) <
      (δ ^ 2 / 2) / 4 :=
    hxi_diff (k / 8) (k / 4) le_rfl (by omega) (by omega)
  rcases loc_exists_small_kl M hk16 hε p hL_le hxi_12 htail_lt hD_big with
    ⟨τ₀, hτk, hτ_ge, hτ_lt, hL_tau⟩
  rcases hbad with ⟨j, hjk, hj_ge, r, hr_gt⟩
  have hτj : τ₀ ≤ j := le_trans (le_of_lt hτ_lt) hj_ge
  have htel := LGlobal_telescope_simple M hτj (prefixPath hjk p)
  rw [prefixPath_trans hτj hjk p] at htel
  have htail_τj : totalWeight M * ∑ i ∈ Finset.Ico τ₀ j, (stepSize M i) ^ 2 ≤
      totalWeight M * ∑ i ∈ Finset.Ico (k / 8) k, (stepSize M i) ^ 2 :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hτ_ge hjk)
        (fun i _ _ => sq_nonneg _)) hW.le
  have hxi_τj : xiSum M τ₀ hτj (prefixPath hjk p) < (δ ^ 2 / 2) / 4 :=
    hxi_diff τ₀ j hτ_ge hτj hjk
  have hL_j_lt : LGlobal M (phiAt M (prefixPath hjk p)) < δ ^ 2 / 2 := by linarith
  have hkl_r : klRow M r (phiAt M (prefixPath hjk p) r) < δ ^ 2 / 2 := by
    have h1 : rowWeight M r * klRow M r (phiAt M (prefixPath hjk p) r) ≤
        LGlobal M (phiAt M (prefixPath hjk p)) :=
      Finset.single_le_sum (fun r' _ => mul_nonneg (rowWeight_pos M r').le
        (klRow_nonneg M r' (phiAt M (prefixPath hjk p) r'))) (Finset.mem_univ r)
    nlinarith [rowWeight_ge_one M r, klRow_nonneg M r (phiAt M (prefixPath hjk p) r)]
  have hpin := pinsker_klRow M r (phiAt M (prefixPath hjk p) r)
  have hL1_comm : rowL1 (muAt M (prefixPath hjk p) r) (muStar M r) =
      rowL1 (muStar M r) (softmax (phiAt M (prefixPath hjk p) r)) := by
    unfold rowL1 muAt softmaxRowwise
    refine Finset.sum_congr rfl (fun y _ => abs_sub_comm _ _)
  rw [← hL1_comm] at hpin
  have hsq_lt : (rowL1 (muAt M (prefixPath hjk p) r) (muStar M r)) ^ 2 < δ ^ 2 := by linarith
  nlinarith [sq_nonneg (rowL1 (muAt M (prefixPath hjk p) r) (muStar M r) - δ)]

theorem high_prob_localization (M : TabularInstance nX nA) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ : ℕ, ∃ c₁ c₂ : ℝ, 16 ≤ k₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ k ≥ k₀, probAt M k (BadLocEvent M δ k) ≤
        Real.exp (-c₁ * (Real.log (k : ℝ)) ^ 2) +
          2 * Real.exp (-c₂ * (k : ℝ) ^ (2 * M.b - 1)) := by
  let ε : ℝ := δ ^ 2 / 2
  have hε : 0 < ε := by dsimp only [ε]; positivity
  let η : ℝ := (1 - M.b) / 4
  have hη : 0 < η := by dsimp only [η]; linarith [M.hb_lt]
  have hpmin : 0 < pMin M := pMin_pos M
  have hW : 0 < totalWeight M := totalWeight_pos M
  have hA2 : 0 < A2Bound M := A2Bound_pos M
  have hq : 0 < 2 * M.b - 1 := by linarith [M.hb_gt]
  have hcpos : 0 < M.c := M.hc_pos
  have hnX : (0 : ℝ) < (nX : ℝ) := Nat.cast_pos.mpr M.hnX
  have hcl : 0 < CL M := CL_pos M
  let c₁ : ℝ := (η * pMin M) ^ 2 / (8 * (totalWeight M) ^ 2 * A2Bound M)
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  let c₂ : ℝ := ((ε / 8) ^ 2 * (2 * M.b - 1)) / (8 * (totalWeight M) ^ 2 * M.c ^ 2) *
    ((1 / 16 : ℝ) ^ (2 * M.b - 1))
  have hc₂ : 0 < c₂ := by
    have h16 : (0 : ℝ) < (1 / 16 : ℝ) ^ (2 * M.b - 1) := Real.rpow_pos_of_pos (by norm_num) _
    dsimp only [c₂]; positivity
  let c_rho : ℝ := Real.exp (-(CL M + Real.log (nX : ℝ)) / pMin M)
  have hc_rho : 0 < c_rho := Real.exp_pos _
  let D_drift : ℝ := (1 - (qGamma M) ^ 3) * (c_rho ^ 2 / ((nX : ℝ) * totalWeight M)) *
    (ε ^ 2 / 4) * (M.c / 16)
  have hD_drift : 0 < D_drift := by
    have hq3 := one_sub_qGamma_cube_pos M
    dsimp only [D_drift]; positivity
  let R : ℝ := 4 * totalWeight M * M.c ^ 2 / ((2 * M.b - 1) * ε)
  have hRpos : 0 < R := by dsimp only [R]; positivity
  let K_tail : ℕ := Nat.ceil (R ^ (1 / (2 * M.b - 1))) * 16 + 16
  let B_dr : ℝ := (CL M + ε / 2 + 1) / D_drift + η * pMin M / (η * D_drift) + 2
  have hB_dr : 0 < B_dr := by dsimp only [B_dr]; positivity
  let K_drift : ℕ := Nat.ceil (B_dr ^ (1 / η)) + 16
  let k₀ : ℕ := max 16 (max K_tail K_drift)
  refine ⟨k₀, c₁, c₂, le_max_left _ _, hc₁, hc₂, fun k hk => ?_⟩
  have hk16 : 16 ≤ k := le_trans (le_max_left _ _) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 16) hk16)
  have hk1_ge1 : 1 ≤ k / 8 := by omega
  have hk1_le_k : k / 8 ≤ k := by omega
  have hk1_ge_k16 : (k : ℝ) / 16 ≤ (k / 8 : ℕ) := by
    have hnat : k ≤ 16 * (k / 8) := by omega
    have hreal : (k : ℝ) ≤ 16 * ((k / 8 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hk_log_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 16) hk16))
  -- Verify htail_lt
  have htail_lt : totalWeight M * (∑ j ∈ Finset.Ico (k / 8) k, (stepSize M j) ^ 2) < ε / 4 := by
    have hsum := sum_stepSize_sq_Ico_le M hk1_ge1 hk1_le_k
    have hk_ge_tail : K_tail ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    have hk1_gt : R ^ (1 / (2 * M.b - 1)) < ((k / 8 : ℕ) : ℝ) := by
      have hceil : Nat.ceil (R ^ (1 / (2 * M.b - 1))) < k / 8 := by
        change Nat.ceil (R ^ (1 / (2 * M.b - 1))) * 16 + 16 ≤ k at hk_ge_tail; omega
      have h1 : R ^ (1 / (2 * M.b - 1)) ≤ (Nat.ceil (R ^ (1 / (2 * M.b - 1))) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (R ^ (1 / (2 * M.b - 1))) : ℝ) < ((k / 8 : ℕ) : ℝ) := by exact_mod_cast hceil
      linarith
    have hpow_gt : R < ((k / 8 : ℕ) : ℝ) ^ (2 * M.b - 1) := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hRpos.le _) hk1_gt hq
      rw [← Real.rpow_mul hRpos.le] at h1
      have hmul : 1 / (2 * M.b - 1) * (2 * M.b - 1) = 1 := by field_simp [hq.ne']
      rw [hmul, Real.rpow_one] at h1
      exact h1
    have hk1_pos : (0 : ℝ) < ((k / 8 : ℕ) : ℝ) := Nat.cast_pos.mpr hk1_ge1
    have hneg_lt : ((k / 8 : ℕ) : ℝ) ^ (-(2 * M.b - 1)) < R⁻¹ := by
      rw [Real.rpow_neg hk1_pos.le]
      exact (inv_lt_inv₀ (Real.rpow_pos_of_pos hk1_pos _) hRpos).mpr hpow_gt
    calc totalWeight M * ∑ j ∈ Finset.Ico (k / 8) k, (stepSize M j) ^ 2
        ≤ totalWeight M * ((M.c ^ 2 / (2 * M.b - 1)) * ((k / 8 : ℕ) : ℝ) ^ (-(2 * M.b - 1))) :=
          mul_le_mul_of_nonneg_left hsum hW.le
      _ < totalWeight M * ((M.c ^ 2 / (2 * M.b - 1)) * R⁻¹) := by
          have hfac : 0 < totalWeight M * (M.c ^ 2 / (2 * M.b - 1)) := by positivity
          have := mul_lt_mul_of_pos_left hneg_lt hfac
          linarith
      _ = ε / 4 := by
          dsimp only [R]
          field_simp [hW.ne', hcpos.ne', hq.ne', hε.ne']
  -- Verify hD_big
  have hD_big : CL M + η * pMin M * Real.log (k : ℝ) + ε / 2 < D_drift * (k : ℝ) ^ (2 * η) := by
    have hk_ge_drift : K_drift ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    set u := (k : ℝ) ^ η
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hkpos η
    have hu_ge : B_dr ≤ u := by
      have h1 : B_dr ^ (1 / η) ≤ (k : ℝ) := by
        have hle : Nat.ceil (B_dr ^ (1 / η)) ≤ k := by
          change Nat.ceil (B_dr ^ (1 / η)) + 16 ≤ k at hk_ge_drift; omega
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hB_dr.le _) h1 hη.le
      rw [← Real.rpow_mul hB_dr.le] at h2
      have hmul : 1 / η * η = 1 := by field_simp [hη.ne']
      rw [hmul, Real.rpow_one] at h2
      exact h2
    have hu_sq : u ^ 2 = (k : ℝ) ^ (2 * η) := by
      dsimp only [u]
      rw [← Real.rpow_natCast ((k : ℝ) ^ η) 2, ← Real.rpow_mul hkpos.le]
      congr 1; push_cast; ring
    have hlog_le : Real.log (k : ℝ) ≤ u / η := log_le_rpow_div hkpos hη
    have hB1 : (CL M + ε / 2 + 1) / D_drift + η * pMin M / (η * D_drift) < u := by
      change (CL M + ε / 2 + 1) / D_drift + η * pMin M / (η * D_drift) + 2 ≤ u at hu_ge
      linarith
    have hu1 : 1 ≤ u := by
      have h0 : 0 ≤ (CL M + ε / 2 + 1) / D_drift + η * pMin M / (η * D_drift) := by positivity
      linarith
    rw [← hu_sq]
    have h1 : CL M + ε / 2 + 1 + (η * pMin M / η) < D_drift * u := by
      have hmul := mul_lt_mul_of_pos_left hB1 hD_drift
      have halg : D_drift * ((CL M + ε / 2 + 1) / D_drift + η * pMin M / (η * D_drift)) =
          CL M + ε / 2 + 1 + (η * pMin M / η) := by
        field_simp [hD_drift.ne', hη.ne']
      linarith
    have h2 : η * pMin M * Real.log (k : ℝ) ≤ (η * pMin M / η) * u := by
      have := mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hη.le hpmin.le)
      linarith [show η * pMin M * (u / η) = η * pMin M / η * u by ring]
    have h3 : (CL M + ε / 2 + 1) * u + (η * pMin M / η) * u < D_drift * u ^ 2 := by
      have hmul := mul_lt_mul_of_pos_right h1 hu_pos
      linarith only [hmul]
    have h4 : CL M + ε / 2 ≤ (CL M + ε / 2 + 1) * u := by
      have hpos1 : 0 ≤ CL M + ε / 2 + 1 := by linarith only [hcl, hε]
      have hmul := mul_le_mul_of_nonneg_left hu1 hpos1
      linarith only [hmul]
    linarith only [h2, h3, h4]
  -- Apply loc_bad_subset and Azuma-Hoeffding
  let E1 : Path nX nA k → Prop := hitMax M 1 0 (η * pMin M * Real.log (k : ℝ)) (Nat.zero_le k)
  let E2 : Path nX nA k → Prop := hitMax M 1 (k / 8) (ε / 8) hk1_le_k
  let E3 : Path nX nA k → Prop := hitMax M (-1) (k / 8) (ε / 8) hk1_le_k
  have hP1 : probAt M k E1 ≤ Real.exp (-c₁ * (Real.log (k : ℝ)) ^ 2) := by
    have hV : ∑ j ∈ Finset.Ico 0 k, (stepSize M j) ^ 2 ≤ A2Bound M := by
      rw [Nat.Ico_zero_eq_range]; exact sum_stepSize_sq_range_le M k
    have h := maximal_azuma_xi M (sgn := 1) (by norm_num) (Nat.zero_le k)
      (mul_pos (mul_pos hη hpmin) hk_log_pos) hA2 hV
    convert h using 2
    dsimp only [c₁]; ring
  have hV2 : ∑ j ∈ Finset.Ico (k / 8) k, (stepSize M j) ^ 2 ≤
      (M.c ^ 2 / (2 * M.b - 1)) * ((k / 8 : ℕ) : ℝ) ^ (-(2 * M.b - 1)) :=
    sum_stepSize_sq_Ico_le M hk1_ge1 hk1_le_k
  have hV2_pos : 0 < (M.c ^ 2 / (2 * M.b - 1)) * ((k / 8 : ℕ) : ℝ) ^ (-(2 * M.b - 1)) := by
    have hk1p : (0 : ℝ) < ((k / 8 : ℕ) : ℝ) := Nat.cast_pos.mpr hk1_ge1
    have := Real.rpow_pos_of_pos hk1p (-(2 * M.b - 1))
    positivity
  have hExp2_le : Real.exp (-((ε / 8) ^ 2) / (8 * (totalWeight M) ^ 2 *
      ((M.c ^ 2 / (2 * M.b - 1)) * ((k / 8 : ℕ) : ℝ) ^ (-(2 * M.b - 1))))) ≤
      Real.exp (-c₂ * (k : ℝ) ^ (2 * M.b - 1)) := by
    apply Real.exp_le_exp.mpr
    have hk1p : (0 : ℝ) < ((k / 8 : ℕ) : ℝ) := Nat.cast_pos.mpr hk1_ge1
    have hpow_ge : ((1 / 16 : ℝ) ^ (2 * M.b - 1)) * (k : ℝ) ^ (2 * M.b - 1) ≤
        ((k / 8 : ℕ) : ℝ) ^ (2 * M.b - 1) := by
      rw [← Real.mul_rpow (by norm_num) hkpos.le]
      have hrew : (1 / 16 : ℝ) * (k : ℝ) = (k : ℝ) / 16 := by ring
      rw [hrew]
      exact Real.rpow_le_rpow (by positivity) hk1_ge_k16 hq.le
    have hrew_l : -((ε / 8) ^ 2) / (8 * (totalWeight M) ^ 2 *
        ((M.c ^ 2 / (2 * M.b - 1)) * ((k / 8 : ℕ) : ℝ) ^ (-(2 * M.b - 1)))) =
        -(((ε / 8) ^ 2 * (2 * M.b - 1)) / (8 * (totalWeight M) ^ 2 * M.c ^ 2)) *
          ((k / 8 : ℕ) : ℝ) ^ (2 * M.b - 1) := by
      rw [Real.rpow_neg hk1p.le]
      have hp : ((k / 8 : ℕ) : ℝ) ^ (2 * M.b - 1) ≠ 0 := (Real.rpow_pos_of_pos hk1p _).ne'
      field_simp [hW.ne', hcpos.ne', hq.ne', hp]
    rw [hrew_l]
    have hfac : 0 ≤ ((ε / 8) ^ 2 * (2 * M.b - 1)) / (8 * (totalWeight M) ^ 2 * M.c ^ 2) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_left hpow_ge hfac
    dsimp only [c₂]
    linarith
  have hP2 : probAt M k E2 ≤ Real.exp (-c₂ * (k : ℝ) ^ (2 * M.b - 1)) :=
    le_trans (maximal_azuma_xi M (sgn := 1) (by norm_num) hk1_le_k (by positivity) hV2_pos hV2) hExp2_le
  have hP3 : probAt M k E3 ≤ Real.exp (-c₂ * (k : ℝ) ^ (2 * M.b - 1)) :=
    le_trans (maximal_azuma_xi M (sgn := -1) (by norm_num) hk1_le_k (by positivity) hV2_pos hV2) hExp2_le
  calc probAt M k (BadLocEvent M δ k)
      ≤ probAt M k (fun p => E1 p ∨ (E2 p ∨ E3 p)) :=
        probAt_mono M k (fun p _ hbad => loc_bad_subset M hδ hk16 htail_lt hD_big p hbad)
    _ ≤ probAt M k E1 + probAt M k (fun p => E2 p ∨ E3 p) := probAt_union_le M k _ _
    _ ≤ probAt M k E1 + (probAt M k E2 + probAt M k E3) :=
        add_le_add_left (probAt_union_le M k _ _) _
    _ ≤ Real.exp (-c₁ * (Real.log (k : ℝ)) ^ 2) +
        2 * Real.exp (-c₂ * (k : ℝ) ^ (2 * M.b - 1)) := by linarith

lemma high_prob_localization_superPolySmall (M : TabularInstance nX nA) {δ : ℝ} (hδ : 0 < δ) :
    IsSuperPolySmall (fun k => probAt M k (BadLocEvent M δ k)) := by
  rcases high_prob_localization M hδ with ⟨k₀, c₁, c₂, _, hc₁, hc₂, hbound⟩
  have hsp := superPolySmall_exp_combo hc₁ hc₂ (by linarith [M.hb_gt] : 0 < 2 * M.b - 1)
  intro p ε hε
  rcases hsp p ε hε with ⟨K, hK⟩
  refine ⟨max k₀ K, fun k hk => ?_⟩
  exact le_trans (hbound k (le_trans (le_max_left _ _) hk))
    (hK k (le_trans (le_max_right _ _) hk))

-- ============================================================================
-- Section 6: Zero-Entry Upper Bound via Boundary Potential (Proposition 3)
-- ============================================================================

def GStar (M : TabularInstance nX nA) (r : Row nX nA) : ℝ :=
  posGeomMean M (muStar M) r

lemma GStar_pos (M : TabularInstance nX nA) (r : Row nX nA) : 0 < GStar M r := by
  unfold GStar posGeomMean
  exact Real.rpow_pos_of_pos
    (Finset.prod_pos (fun j hj => (mem_suppSet_iff M r j).mp hj)) _

def vBoundary (M : TabularInstance nX nA) (φ : Logits nX nA)
    (r : Row nX nA) (z : Fin nX) : ℝ :=
  by classical exact if z ∈ zeroSet M r then GStar M r * Real.exp (shiftedLogit M φ r z) else 0

def VRow (M : TabularInstance nX nA) (φ : Logits nX nA) (r : Row nX nA) : ℝ :=
  ∑ z ∈ zeroSet M r, vBoundary M φ r z

def BPot (M : TabularInstance nX nA) (φ : Logits nX nA) : ℝ :=
  ∑ r : Row nX nA, rowWeight M r * VRow M φ r

def indZero (M : TabularInstance nX nA) (r : Row nX nA) (y : Fin nX) : ℝ :=
  by classical exact if y ∈ zeroSet M r then 1 else 0

lemma vBoundary_nonneg (M : TabularInstance nX nA) (φ : Logits nX nA)
    (r : Row nX nA) (z : Fin nX) : 0 ≤ vBoundary M φ r z := by
  unfold vBoundary; classical split_ifs
  · exact mul_nonneg (GStar_pos M r).le (Real.exp_pos _).le
  · exact le_rfl

lemma VRow_nonneg (M : TabularInstance nX nA) (φ : Logits nX nA) (r : Row nX nA) :
    0 ≤ VRow M φ r :=
  Finset.sum_nonneg (fun z _ => vBoundary_nonneg M φ r z)

lemma BPot_nonneg (M : TabularInstance nX nA) (φ : Logits nX nA) : 0 ≤ BPot M φ :=
  Finset.sum_nonneg (fun r _ => mul_nonneg (rowWeight_pos M r).le (VRow_nonneg M φ r))

lemma indZero_eq_sum_indicator (M : TabularInstance nX nA) (r : Row nX nA) (y : Fin nX) :
    ∑ w ∈ zeroSet M r, indicator y w = indZero M r y := by
  unfold indZero indicator
  classical
  by_cases hy : y ∈ zeroSet M r
  · simp only [hy, ↓reduceIte]
    rw [Finset.sum_eq_single y]
    · simp
    · intro w _ hwy; simp [Ne.symm hwy]
    · intro h; exact absurd hy h
  · simp only [hy, ↓reduceIte]
    refine Finset.sum_eq_zero (fun w hw => ?_)
    have hne : y ≠ w := fun heq => hy (heq ▸ hw)
    simp [hne]

lemma posGeomMean_ratio_on_loc (M : TabularInstance nX nA) (φ : Logits nX nA)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hloc : ∀ r : Row nX nA, rowL1 (softmax (φ r)) (muStar M r) ≤ κ * pMin M)
    (r : Row nX nA) :
    (1 - κ) * GStar M r ≤ posGeomMean M (softmaxRowwise φ) r ∧
    posGeomMean M (softmaxRowwise φ) r ≤ (1 + κ) * GStar M r := by
  have hm : (0 : ℝ) < (suppCard M r : ℝ) := Nat.cast_pos.mpr (suppCard_pos M r)
  have h1κ_pos : 0 < 1 - κ := by linarith
  have h1κ_add : 0 < 1 + κ := by linarith
  have hentry : ∀ j ∈ suppSet M r,
      (1 - κ) * muStar M r j ≤ softmax (φ r) j ∧ softmax (φ r) j ≤ (1 + κ) * muStar M r j := by
    intro j hj
    have hmj : 0 < muStar M r j := (mem_suppSet_iff M r j).mp hj
    have hdiff : |softmax (φ r) j - muStar M r j| ≤ κ * pMin M := by
      calc |softmax (φ r) j - muStar M r j|
          ≤ rowL1 (softmax (φ r)) (muStar M r) := by
            unfold rowL1
            exact Finset.single_le_sum (f := fun y => |softmax (φ r) y - muStar M r y|)
              (fun y _ => abs_nonneg _) (Finset.mem_univ j)
        _ ≤ κ * pMin M := hloc r
    have hkp : κ * pMin M ≤ κ * muStar M r j := mul_le_mul_of_nonneg_left (pMin_le M hmj) hκ0
    have habs := abs_le.mp (le_trans hdiff hkp)
    constructor <;> linarith
  have hprod_lo : ((1 - κ) ^ (suppCard M r)) * ∏ j ∈ suppSet M r, muStar M r j ≤
      ∏ j ∈ suppSet M r, softmax (φ r) j := by
    unfold suppCard
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun j hj => mul_nonneg h1κ_pos.le (muStar_nonneg M r j))
      (fun j hj => (hentry j hj).1)
  have hprod_hi : ∏ j ∈ suppSet M r, softmax (φ r) j ≤
      ((1 + κ) ^ (suppCard M r)) * ∏ j ∈ suppSet M r, muStar M r j := by
    unfold suppCard
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun j _ => softmax_nonneg M.hnX (φ r) j)
      (fun j hj => (hentry j hj).2)
  have hprod_mu_nonneg : 0 ≤ ∏ j ∈ suppSet M r, muStar M r j :=
    Finset.prod_nonneg (fun j _ => muStar_nonneg M r j)
  have hpow_cancel : ∀ x : ℝ, 0 < x → (x ^ (suppCard M r)) ^ (1 / (suppCard M r : ℝ)) = x := by
    intro x hx
    rw [← Real.rpow_natCast x (suppCard M r), ← Real.rpow_mul hx.le]
    have hmul : (suppCard M r : ℝ) * (1 / (suppCard M r : ℝ)) = 1 := by field_simp [hm.ne']
    rw [hmul, Real.rpow_one]
  constructor
  · have hr := Real.rpow_le_rpow (mul_nonneg (pow_nonneg h1κ_pos.le _) hprod_mu_nonneg)
      hprod_lo (by positivity : 0 ≤ 1 / (suppCard M r : ℝ))
    rw [Real.mul_rpow (pow_nonneg h1κ_pos.le _) hprod_mu_nonneg, hpow_cancel (1 - κ) h1κ_pos] at hr
    exact hr
  · have hr := Real.rpow_le_rpow (Finset.prod_nonneg (fun j _ => softmax_nonneg M.hnX (φ r) j))
      hprod_hi (by positivity : 0 ≤ 1 / (suppCard M r : ℝ))
    rw [Real.mul_rpow (pow_nonneg h1κ_add.le _) hprod_mu_nonneg, hpow_cancel (1 + κ) h1κ_add] at hr
    exact hr

lemma softmax_vs_vBoundary_on_loc (M : TabularInstance nX nA) (φ : Logits nX nA)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hloc : ∀ r : Row nX nA, rowL1 (softmax (φ r)) (muStar M r) ≤ κ * pMin M)
    (r : Row nX nA) {z : Fin nX} (hz : z ∈ zeroSet M r) :
    (1 - κ) * vBoundary M φ r z ≤ softmax (φ r) z ∧
    softmax (φ r) z ≤ (1 + κ) * vBoundary M φ r z := by
  obtain ⟨hlo, hhi⟩ := posGeomMean_ratio_on_loc M φ hκ0 hκ1 hloc r
  rw [softmax_eq_posGeomMean_mul_exp M φ r z]
  unfold vBoundary
  classical
  simp only [hz, ↓reduceIte]
  have hexp : 0 < Real.exp (shiftedLogit M φ r z) := Real.exp_pos _
  constructor
  · have := mul_le_mul_of_nonneg_right hlo hexp.le; linarith
  · have := mul_le_mul_of_nonneg_right hhi hexp.le; linarith

lemma zeroMass_vs_VRow_on_loc (M : TabularInstance nX nA) (φ : Logits nX nA)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hloc : ∀ r : Row nX nA, rowL1 (softmax (φ r)) (muStar M r) ≤ κ * pMin M)
    (r : Row nX nA) :
    (1 - κ) * VRow M φ r ≤ zeroMass M (softmaxRowwise φ) r ∧
    zeroMass M (softmaxRowwise φ) r ≤ (1 + κ) * VRow M φ r := by
  unfold VRow zeroMass softmaxRowwise
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum (fun z hz => (softmax_vs_vBoundary_on_loc M φ hκ0 hκ1 hloc r hz).1)
  · exact Finset.sum_le_sum (fun z hz => (softmax_vs_vBoundary_on_loc M φ hκ0 hκ1 hloc r hz).2)

lemma abs_shiftedLogit_increment_le (M : TabularInstance nX nA) (j : ℕ) (φ : Logits nX nA)
    (ω : StepOutcome nX nA) (r : Row nX nA) (hQ : 0 < Q M r (ω r).1)
    {z : Fin nX} (hz : z ∈ zeroSet M r) :
    |shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z| ≤
      2 * stepSize M j * (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r) := by
  rw [shiftedLogit_increment M j φ ω r hQ hz, abs_mul, abs_of_pos (stepSize_pos M j)]
  have h1 : |M.γ * indicator (ω r).2 z - softmax (φ r) z| ≤
      indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r := by
    have ha : |M.γ * indicator (ω r).2 z| ≤ indZero M r (ω r).2 := by
      have hind_le : indicator (ω r).2 z ≤ indZero M r (ω r).2 := by
        unfold indicator indZero; classical
        split_ifs with h1 h2
        · exact le_rfl
        · subst h1; exact absurd hz h2
        · norm_num
        · exact le_rfl
      have hind0 : 0 ≤ indicator (ω r).2 z := by unfold indicator; split_ifs <;> norm_num
      rw [abs_of_nonneg (mul_nonneg M.hγ_pos.le hind0)]
      have hγ1 := M.hγ_lt
      nlinarith
    have hb : |softmax (φ r) z| ≤ zeroMass M (softmaxRowwise φ) r := by
      rw [abs_of_nonneg (softmax_nonneg M.hnX (φ r) z)]
      exact Finset.single_le_sum (fun w _ => softmax_nonneg M.hnX (φ r) w) hz
    exact le_trans (abs_sub _ _) (add_le_add ha hb)
  have h2 : |(1 / (suppCard M r : ℝ)) *
      ∑ w ∈ zeroSet M r, (M.γ * indicator (ω r).2 w - softmax (φ r) w)| ≤
      indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r := by
    have hm1 : (1 : ℝ) ≤ (suppCard M r : ℝ) := by exact_mod_cast suppCard_pos M r
    have hinv_le : 1 / (suppCard M r : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hm1
    have hinv0 : 0 ≤ 1 / (suppCard M r : ℝ) := by positivity
    rw [abs_mul, abs_of_nonneg hinv0]
    have hsum_eq : ∑ w ∈ zeroSet M r, (M.γ * indicator (ω r).2 w - softmax (φ r) w) =
        M.γ * indZero M r (ω r).2 - zeroMass M (softmaxRowwise φ) r := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, indZero_eq_sum_indicator]
      rfl
    rw [hsum_eq]
    have hiz0 : 0 ≤ indZero M r (ω r).2 := by unfold indZero; classical split_ifs <;> norm_num
    have hzm0 : 0 ≤ zeroMass M (softmaxRowwise φ) r :=
      zeroMass_nonneg M (fun r' y => softmax_nonneg M.hnX (φ r') y) r
    have habs_s : |M.γ * indZero M r (ω r).2 - zeroMass M (softmaxRowwise φ) r| ≤
        indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r := by
      calc |M.γ * indZero M r (ω r).2 - zeroMass M (softmaxRowwise φ) r|
          ≤ |M.γ * indZero M r (ω r).2| + |zeroMass M (softmaxRowwise φ) r| := abs_sub _ _
        _ = M.γ * indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r := by
            rw [abs_of_nonneg (mul_nonneg M.hγ_pos.le hiz0), abs_of_nonneg hzm0]
        _ ≤ indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r := by
            have := M.hγ_lt; nlinarith
    calc (1 / (suppCard M r : ℝ)) * |M.γ * indZero M r (ω r).2 - zeroMass M (softmaxRowwise φ) r|
        ≤ 1 * |M.γ * indZero M r (ω r).2 - zeroMass M (softmaxRowwise φ) r| :=
          mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
      _ ≤ indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r := by linarith
  have htri := le_trans (abs_add_le _ _) (add_le_add h1 h2)
  have hmul := mul_le_mul_of_nonneg_left htri (stepSize_nonneg M j)
  linarith

lemma abs_shiftedLogit_increment_le_4c (M : TabularInstance nX nA) (j : ℕ) (φ : Logits nX nA)
    (ω : StepOutcome nX nA) (r : Row nX nA) (hQ : 0 < Q M r (ω r).1)
    {z : Fin nX} (hz : z ∈ zeroSet M r) :
    |shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z| ≤ 4 * M.c := by
  have h1 := abs_shiftedLogit_increment_le M j φ ω r hQ hz
  have hiz : indZero M r (ω r).2 ≤ 1 := by unfold indZero; classical split_ifs <;> norm_num
  have hzm : zeroMass M (softmaxRowwise φ) r ≤ 1 :=
    zeroMass_le_one M (fun r' y => softmax_nonneg M.hnX (φ r') y)
      (fun r' => softmax_sum M.hnX (φ r')) r
  have ha : stepSize M j ≤ M.c := stepSize_le_c M j
  have ha0 : 0 ≤ stepSize M j := stepSize_nonneg M j
  nlinarith

-- First-order and second-order drift of BPot on the localized region
lemma BPot_condExp_first_order (M : TabularInstance nX nA) (j : ℕ) (φ : Logits nX nA)
    (hloc : ∀ r : Row nX nA, rowL1 (softmax (φ r)) (muStar M r) ≤
      ((1 - (qGamma M) ^ 3) / 4) * pMin M) :
    condExp M φ (fun ω => ∑ r : Row nX nA, rowWeight M r *
      ∑ z ∈ zeroSet M r, vBoundary M φ r z *
        (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z)) ≤
      -((1 - (qGamma M) ^ 3) / 2) * stepSize M j *
        ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2 := by
  set κ := (1 - (qGamma M) ^ 3) / 4
  have hκ0 : 0 ≤ κ := by dsimp only [κ]; linarith [one_sub_qGamma_cube_pos M]
  have hκ1 : κ < 1 := by
    have hq0 : 0 < (qGamma M) ^ 3 := pow_pos (qGamma_pos M) 3
    dsimp only [κ]; linarith
  have hcoeff_ge : (1 - (qGamma M) ^ 3) / 2 ≤ (1 - κ) - (qGamma M) ^ 3 * (1 + κ) := by
    have hq3_lt : (qGamma M) ^ 3 < 1 := by linarith [one_sub_qGamma_cube_pos M]
    have hq3_pos : 0 < (qGamma M) ^ 3 := pow_pos (qGamma_pos M) 3
    dsimp only [κ]; nlinarith
  have hγq : M.γ * (qGamma M)⁻¹ = (qGamma M) ^ 3 := by
    rw [← qGamma_pow_four M]; field_simp [(qGamma_pos M).ne']
  -- Evaluate condExp using shiftedLogit_increment on positive-probability outcomes
  have heq_cond : condExp M φ (fun ω => ∑ r : Row nX nA, rowWeight M r *
      ∑ z ∈ zeroSet M r, vBoundary M φ r z *
        (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z)) =
      -stepSize M j * (
        (∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, vBoundary M φ r z *
          (softmax (φ r) z - M.γ * ∑ r', Q M r r' * softmax (φ r') z)) +
        (∑ r : Row nX nA, suppWeight M r * VRow M φ r *
          (zeroMass M (softmaxRowwise φ) r -
            M.γ * ∑ r', Q M r r' * ∑ w ∈ zeroSet M r, softmax (φ r') w))) := by
    have hpt : ∀ ω : StepOutcome nX nA, 0 < stepProb M φ ω →
        (∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, vBoundary M φ r z *
          (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z)) =
        stepSize M j * (∑ r : Row nX nA, rowWeight M r *
          ((∑ z ∈ zeroSet M r, vBoundary M φ r z * (M.γ * indicator (ω r).2 z - softmax (φ r) z)) +
           (1 / (suppCard M r : ℝ)) * VRow M φ r *
             ∑ w ∈ zeroSet M r, (M.γ * indicator (ω r).2 w - softmax (φ r) w))) := by
      intro ω hω
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have hQ := stepProb_pos_Q_pos M φ ω hω r
      have hinner : ∑ z ∈ zeroSet M r, vBoundary M φ r z *
            (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z) =
          stepSize M j * ((∑ z ∈ zeroSet M r, vBoundary M φ r z * (M.γ * indicator (ω r).2 z - softmax (φ r) z)) +
            (1 / (suppCard M r : ℝ)) * VRow M φ r *
              ∑ w ∈ zeroSet M r, (M.γ * indicator (ω r).2 w - softmax (φ r) w)) := by
        have hterm : ∀ z ∈ zeroSet M r,
            vBoundary M φ r z * (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z) =
            stepSize M j * (vBoundary M φ r z * (M.γ * indicator (ω r).2 z - softmax (φ r) z)) +
            vBoundary M φ r z * (stepSize M j * (1 / (suppCard M r : ℝ)) *
              ∑ w ∈ zeroSet M r, (M.γ * indicator (ω r).2 w - softmax (φ r) w)) := by
          intro z hz
          rw [shiftedLogit_increment M j φ ω r hQ hz]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        unfold VRow; ring
      rw [hinner]; ring
    have hce_eq : condExp M φ (fun ω => ∑ r : Row nX nA, rowWeight M r *
        ∑ z ∈ zeroSet M r, vBoundary M φ r z *
          (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z)) =
        condExp M φ (fun ω => stepSize M j * (∑ r : Row nX nA, rowWeight M r *
          ((∑ z ∈ zeroSet M r, vBoundary M φ r z * (M.γ * indicator (ω r).2 z - softmax (φ r) z)) +
           (1 / (suppCard M r : ℝ)) * VRow M φ r *
             ∑ w ∈ zeroSet M r, (M.γ * indicator (ω r).2 w - softmax (φ r) w)))) := by
      unfold condExp
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      rcases eq_or_lt_of_le (stepProb_nonneg M φ ω) with h0 | hpos
      · rw [← h0]; simp
      · dsimp only; rw [hpt ω hpos]
    rw [hce_eq, condExp_const_mul, condExp_sum]
    have hrow_ce : ∀ r : Row nX nA,
        condExp M φ (fun ω => rowWeight M r *
          ((∑ z ∈ zeroSet M r, vBoundary M φ r z * (M.γ * indicator (ω r).2 z - softmax (φ r) z)) +
           (1 / (suppCard M r : ℝ)) * VRow M φ r *
             ∑ w ∈ zeroSet M r, (M.γ * indicator (ω r).2 w - softmax (φ r) w))) =
        -(rowWeight M r * ∑ z ∈ zeroSet M r, vBoundary M φ r z *
            (softmax (φ r) z - M.γ * ∑ r', Q M r r' * softmax (φ r') z)) -
        suppWeight M r * VRow M φ r *
            (zeroMass M (softmaxRowwise φ) r -
              M.γ * ∑ r', Q M r r' * ∑ w ∈ zeroSet M r, softmax (φ r') w) := by
      intro r
      rw [condExp_const_mul, condExp_add, condExp_sum, condExp_const_mul, condExp_sum]
      have h1 : ∀ z : Fin nX,
          condExp M φ (fun ω => vBoundary M φ r z * (M.γ * indicator (ω r).2 z - softmax (φ r) z)) =
          -(vBoundary M φ r z * (softmax (φ r) z - M.γ * ∑ r', Q M r r' * softmax (φ r') z)) := by
        intro z
        rw [condExp_const_mul, condExp_sub, condExp_const_mul, condExp_row_Y_indicator, condExp_const]
        ring
      have h2 : ∀ w : Fin nX,
          condExp M φ (fun ω => M.γ * indicator (ω r).2 w - softmax (φ r) w) =
          -(softmax (φ r) w - M.γ * ∑ r', Q M r r' * softmax (φ r') w) := by
        intro w
        rw [condExp_sub, condExp_const_mul, condExp_row_Y_indicator, condExp_const]
        ring
      simp_rw [h1, h2, Finset.sum_neg_distrib]
      have hswap : ∑ w ∈ zeroSet M r, (softmax (φ r) w - M.γ * ∑ r', Q M r r' * softmax (φ r') w) =
          zeroMass M (softmaxRowwise φ) r - M.γ * ∑ r', Q M r r' * ∑ w ∈ zeroSet M r, softmax (φ r') w := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 2
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun r' _ => ?_)
        rw [Finset.mul_sum]
      rw [hswap]
      unfold suppWeight; ring
    simp_rw [hrow_ce]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  rw [heq_cond]
  -- Lower bound Sum 1 using Lemma 2 (with rowWeight)
  have hSum1 : ((1 - (qGamma M) ^ 3) / 2) *
      ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2 ≤
      ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, vBoundary M φ r z *
        (softmax (φ r) z - M.γ * ∑ r', Q M r r' * softmax (φ r') z) := by
    have hsplit : ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, vBoundary M φ r z *
        (softmax (φ r) z - M.γ * ∑ r', Q M r r' * softmax (φ r') z) =
        (∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, vBoundary M φ r z * softmax (φ r) z) -
        M.γ * ∑ r : Row nX nA, ∑ r' : Row nX nA, rowWeight M r * Q M r r' *
          ∑ z ∈ zeroSet M r, vBoundary M φ r z * softmax (φ r') z := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      have h1 : ∀ z ∈ zeroSet M r, rowWeight M r * (vBoundary M φ r z * (M.γ * ∑ r', Q M r r' * softmax (φ r') z)) =
          ∑ r' : Row nX nA, M.γ * (rowWeight M r * Q M r r' * (vBoundary M φ r z * softmax (φ r') z)) := by
        intro z _
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r' _ => by ring)
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r' _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hsplit]
    have hdiag : (1 - κ) * ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2 ≤
        ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, vBoundary M φ r z * softmax (φ r) z := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun r _ => ?_)
      rw [← mul_assoc, mul_comm (1 - κ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (rowWeight_pos M r).le
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun z hz => ?_)
      have hlo := (softmax_vs_vBoundary_on_loc M φ hκ0 hκ1 hloc r hz).1
      have hv0 := vBoundary_nonneg M φ r z
      have := mul_le_mul_of_nonneg_left hlo hv0
      linarith
    have hcross : ∑ r : Row nX nA, ∑ r' : Row nX nA, rowWeight M r * Q M r r' *
          ∑ z ∈ zeroSet M r, vBoundary M φ r z * softmax (φ r') z ≤
        (1 + κ) * (qGamma M)⁻¹ *
          ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2 := by
      have hle1 : ∑ r : Row nX nA, ∑ r' : Row nX nA, rowWeight M r * Q M r r' *
            ∑ z ∈ zeroSet M r, vBoundary M φ r z * softmax (φ r') z ≤
          (1 + κ) * ∑ r : Row nX nA, ∑ r' : Row nX nA, rowWeight M r * Q M r r' *
            ∑ z : Fin nX, vBoundary M φ r z * vBoundary M φ r' z := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun r _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun r' _ => ?_)
        rcases eq_or_lt_of_le (Q_nonneg M r r') with hQ0 | hQpos
        · rw [← hQ0]; simp
        · have hsub_z : ∑ z ∈ zeroSet M r, vBoundary M φ r z * softmax (φ r') z ≤
              (1 + κ) * ∑ z : Fin nX, vBoundary M φ r z * vBoundary M φ r' z := by
            have h1 : ∑ z ∈ zeroSet M r, vBoundary M φ r z * softmax (φ r') z ≤
                ∑ z ∈ zeroSet M r, (1 + κ) * (vBoundary M φ r z * vBoundary M φ r' z) := by
              refine Finset.sum_le_sum (fun z hz => ?_)
              have hz' : z ∈ zeroSet M r' := zeroSet_mono M hQpos hz
              have hhi := (softmax_vs_vBoundary_on_loc M φ hκ0 hκ1 hloc r' hz').2
              have hv0 := vBoundary_nonneg M φ r z
              have := mul_le_mul_of_nonneg_left hhi hv0
              linarith
            have h2 : ∑ z ∈ zeroSet M r, vBoundary M φ r z * vBoundary M φ r' z =
                ∑ z : Fin nX, vBoundary M φ r z * vBoundary M φ r' z := by
              refine Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => ?_)
              unfold vBoundary; classical simp [hz]
            rw [← Finset.mul_sum, h2] at h1
            exact h1
          have hmul := mul_le_mul_of_nonneg_left hsub_z (mul_nonneg (rowWeight_pos M r).le hQpos.le)
          linarith
      have hcs := weighted_cs_contraction M Finset.univ (rowWeight M)
        (fun r => (rowWeight_pos M r).le) (rowWeight_Q_le M) (vBoundary M φ)
      have hsum_v : ∀ r, ∑ z : Fin nX, (vBoundary M φ r z) ^ 2 =
          ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2 := fun r => by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => ?_)
        unfold vBoundary; classical simp [hz]
      simp_rw [hsum_v] at hcs
      have hmul := mul_le_mul_of_nonneg_left hcs (by linarith : 0 ≤ 1 + κ)
      linarith
    have hmul_γ := mul_le_mul_of_nonneg_left hcross M.hγ_pos.le
    have halg_γ : M.γ * ((1 + κ) * (qGamma M)⁻¹ *
        ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2) =
        (qGamma M) ^ 3 * (1 + κ) *
          ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2 := by
      calc M.γ * ((1 + κ) * (qGamma M)⁻¹ * ∑ r, rowWeight M r * ∑ z ∈ zeroSet M r, vBoundary M φ r z ^ 2)
          = (M.γ * (qGamma M)⁻¹) * (1 + κ) * ∑ r, rowWeight M r * ∑ z ∈ zeroSet M r, vBoundary M φ r z ^ 2 := by ring
        _ = _ := by rw [hγq]
    have hsum_nonneg : 0 ≤ ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2 :=
      Finset.sum_nonneg (fun r _ => mul_nonneg (rowWeight_pos M r).le (Finset.sum_nonneg (fun z _ => sq_nonneg _)))
    have hlast := mul_le_mul_of_nonneg_right hcoeff_ge hsum_nonneg
    linarith
  -- Lower bound Sum 2 ≥ 0 using Lemma 2 (with suppWeight)
  have hSum2 : 0 ≤ ∑ r : Row nX nA, suppWeight M r * VRow M φ r *
      (zeroMass M (softmaxRowwise φ) r -
        M.γ * ∑ r', Q M r r' * ∑ w ∈ zeroSet M r, softmax (φ r') w) := by
    have hsplit : ∑ r : Row nX nA, suppWeight M r * VRow M φ r *
        (zeroMass M (softmaxRowwise φ) r -
          M.γ * ∑ r', Q M r r' * ∑ w ∈ zeroSet M r, softmax (φ r') w) =
        (∑ r : Row nX nA, suppWeight M r * VRow M φ r * zeroMass M (softmaxRowwise φ) r) -
        M.γ * ∑ r : Row nX nA, ∑ r' : Row nX nA, suppWeight M r * Q M r r' *
          (VRow M φ r * ∑ w ∈ zeroSet M r, softmax (φ r') w) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r' _ => by ring)
    rw [hsplit]
    have hdiag : (1 - κ) * ∑ r : Row nX nA, suppWeight M r * (VRow M φ r) ^ 2 ≤
        ∑ r : Row nX nA, suppWeight M r * VRow M φ r * zeroMass M (softmaxRowwise φ) r := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun r _ => ?_)
      have hlo := (zeroMass_vs_VRow_on_loc M φ hκ0 hκ1 hloc r).1
      have hsw := (suppWeight_pos M r).le
      have hV := VRow_nonneg M φ r
      have hmul := mul_le_mul_of_nonneg_left hlo (mul_nonneg hsw hV)
      linarith only [hmul]
    have hcross : ∑ r : Row nX nA, ∑ r' : Row nX nA, suppWeight M r * Q M r r' *
          (VRow M φ r * ∑ w ∈ zeroSet M r, softmax (φ r') w) ≤
        (1 + κ) * (qGamma M)⁻¹ * ∑ r : Row nX nA, suppWeight M r * (VRow M φ r) ^ 2 := by
      have hle1 : ∑ r : Row nX nA, ∑ r' : Row nX nA, suppWeight M r * Q M r r' *
            (VRow M φ r * ∑ w ∈ zeroSet M r, softmax (φ r') w) ≤
          (1 + κ) * ∑ r : Row nX nA, ∑ r' : Row nX nA, suppWeight M r * Q M r r' *
            (VRow M φ r * VRow M φ r') := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun r _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun r' _ => ?_)
        rcases eq_or_lt_of_le (Q_nonneg M r r') with hQ0 | hQpos
        · rw [← hQ0]; simp
        · have hsub : ∑ w ∈ zeroSet M r, softmax (φ r') w ≤ zeroMass M (softmaxRowwise φ) r' :=
            Finset.sum_le_sum_of_subset_of_nonneg (zeroSet_mono M hQpos)
              (fun w _ _ => softmax_nonneg M.hnX (φ r') w)
          have hhi := (zeroMass_vs_VRow_on_loc M φ hκ0 hκ1 hloc r').2
          have hle_v : ∑ w ∈ zeroSet M r, softmax (φ r') w ≤ (1 + κ) * VRow M φ r' := le_trans hsub hhi
          have hmul := mul_le_mul_of_nonneg_left hle_v
            (mul_nonneg (mul_nonneg (suppWeight_pos M r).le hQpos.le) (VRow_nonneg M φ r))
          linarith
      have hcs := weighted_cs_contraction_scalar M (suppWeight M)
        (fun r => (suppWeight_pos M r).le) (suppWeight_Q_le M) (VRow M φ)
      have hmul := mul_le_mul_of_nonneg_left hcs (by linarith : 0 ≤ 1 + κ)
      linarith
    have hmul_γ := mul_le_mul_of_nonneg_left hcross M.hγ_pos.le
    have halg_γ : M.γ * ((1 + κ) * (qGamma M)⁻¹ * ∑ r, suppWeight M r * (VRow M φ r) ^ 2) =
        (qGamma M) ^ 3 * (1 + κ) * ∑ r, suppWeight M r * (VRow M φ r) ^ 2 := by
      calc M.γ * ((1 + κ) * (qGamma M)⁻¹ * ∑ r, suppWeight M r * VRow M φ r ^ 2)
          = (M.γ * (qGamma M)⁻¹) * (1 + κ) * ∑ r, suppWeight M r * VRow M φ r ^ 2 := by ring
        _ = _ := by rw [hγq]
    have hsum_nonneg : 0 ≤ ∑ r : Row nX nA, suppWeight M r * (VRow M φ r) ^ 2 :=
      Finset.sum_nonneg (fun r _ => mul_nonneg (suppWeight_pos M r).le (sq_nonneg _))
    have hlast := mul_le_mul_of_nonneg_right hcoeff_ge hsum_nonneg
    have hpos_coef : 0 ≤ ((1 - (qGamma M) ^ 3) / 2) * ∑ r, suppWeight M r * (VRow M φ r) ^ 2 :=
      mul_nonneg (by linarith [one_sub_qGamma_cube_pos M]) hsum_nonneg
    linarith
  have htot := add_le_add hSum1 hSum2
  have hmul := mul_le_mul_of_nonneg_left htot (stepSize_nonneg M j)
  linarith

lemma BPot_condExp_second_order (M : TabularInstance nX nA) (j : ℕ) (φ : Logits nX nA)
    (hloc : ∀ r : Row nX nA, rowL1 (softmax (φ r)) (muStar M r) ≤
      ((1 - (qGamma M) ^ 3) / 4) * pMin M) :
    (Real.exp (4 * M.c) / 2) *
      condExp M φ (fun ω => ∑ r : Row nX nA, rowWeight M r *
        ∑ z ∈ zeroSet M r, vBoundary M φ r z *
          (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z) ^ 2) ≤
      8 * Real.exp (4 * M.c) * ((qGamma M)⁻¹ + 1) * (nX : ℝ) * (stepSize M j) ^ 2 *
        ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2 := by
  set κ := (1 - (qGamma M) ^ 3) / 4
  have hκ0 : 0 ≤ κ := by dsimp only [κ]; linarith [one_sub_qGamma_cube_pos M]
  have hκ1 : κ < 1 := by
    have hq0 : 0 < (qGamma M) ^ 3 := pow_pos (qGamma_pos M) 3
    dsimp only [κ]; linarith
  have hε_le_2V : ∀ r, zeroMass M (softmaxRowwise φ) r ≤ 2 * VRow M φ r := fun r => by
    have h := (zeroMass_vs_VRow_on_loc M φ hκ0 hκ1 hloc r).2
    have hV0 := VRow_nonneg M φ r
    nlinarith
  have hpt : ∀ ω : StepOutcome nX nA, 0 < stepProb M φ ω →
      (∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, vBoundary M φ r z *
        (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z) ^ 2) ≤
      8 * (stepSize M j) ^ 2 * ∑ r : Row nX nA, rowWeight M r * VRow M φ r *
        (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r) := by
    intro ω hω
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun r _ => ?_)
    have hQ := stepProb_pos_Q_pos M φ ω hω r
    have hiz0 : 0 ≤ indZero M r (ω r).2 := by unfold indZero; classical split_ifs <;> norm_num
    have hiz_sq : (indZero M r (ω r).2) ^ 2 = indZero M r (ω r).2 := by
      unfold indZero; classical split_ifs <;> norm_num
    have hzm0 : 0 ≤ zeroMass M (softmaxRowwise φ) r :=
      zeroMass_nonneg M (fun r' y => softmax_nonneg M.hnX (φ r') y) r
    have hzm1 : zeroMass M (softmaxRowwise φ) r ≤ 1 :=
      zeroMass_le_one M (fun r' y => softmax_nonneg M.hnX (φ r') y)
        (fun r' => softmax_sum M.hnX (φ r')) r
    have hterm : ∀ z ∈ zeroSet M r,
        vBoundary M φ r z * (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z) ^ 2 ≤
        vBoundary M φ r z * (8 * (stepSize M j) ^ 2 * (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r)) := by
      intro z hz
      have habs := abs_shiftedLogit_increment_le M j φ ω r hQ hz
      have hsq : (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z) ^ 2 ≤
          (2 * stepSize M j * (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r)) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z)]) habs
      have hquad : (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r) ^ 2 ≤
          2 * (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r) := by
        have h1 : (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r) ^ 2 ≤
            2 * ((indZero M r (ω r).2) ^ 2 + (zeroMass M (softmaxRowwise φ) r) ^ 2) := by
          nlinarith [sq_nonneg (indZero M r (ω r).2 - zeroMass M (softmaxRowwise φ) r)]
        have hzm_sq : (zeroMass M (softmaxRowwise φ) r) ^ 2 ≤ zeroMass M (softmaxRowwise φ) r := by
          nlinarith
        linarith
      have hsq2 : (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z) ^ 2 ≤
          8 * (stepSize M j) ^ 2 * (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r) := by
        have hrew : (2 * stepSize M j * (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r)) ^ 2 =
            4 * (stepSize M j) ^ 2 * (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r) ^ 2 := by ring
        rw [hrew] at hsq
        nlinarith [sq_nonneg (stepSize M j)]
      exact mul_le_mul_of_nonneg_left hsq2 (vBoundary_nonneg M φ r z)
    have hsum_r := Finset.sum_le_sum hterm
    rw [← Finset.sum_mul] at hsum_r
    have hmul := mul_le_mul_of_nonneg_left hsum_r (rowWeight_pos M r).le
    unfold VRow
    linarith
  have hce1 : condExp M φ (fun ω => ∑ r : Row nX nA, rowWeight M r *
        ∑ z ∈ zeroSet M r, vBoundary M φ r z *
          (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z) ^ 2) ≤
      8 * (stepSize M j) ^ 2 * ∑ r : Row nX nA, condExp M φ (fun ω => rowWeight M r * VRow M φ r *
        (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r)) := by
    rw [← condExp_sum, ← condExp_const_mul]
    exact condExp_mono M φ hpt
  have hrow_ce : ∀ r : Row nX nA,
      condExp M φ (fun ω => rowWeight M r * VRow M φ r *
        (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r)) ≤
      2 * rowWeight M r * VRow M φ r *
        ((∑ r', Q M r r' * VRow M φ r') + VRow M φ r) := by
    intro r
    rw [condExp_const_mul, condExp_add, condExp_const]
    have hind_ce : condExp M φ (fun ω => indZero M r (ω r).2) ≤ 2 * ∑ r', Q M r r' * VRow M φ r' := by
      have hrw : (fun ω : StepOutcome nX nA => indZero M r (ω r).2) =
          fun ω => ∑ w ∈ zeroSet M r, indicator (ω r).2 w := by
        funext ω; exact (indZero_eq_sum_indicator M r (ω r).2).symm
      rw [hrw, condExp_sum]
      simp_rw [condExp_row_Y_indicator]
      rw [Finset.sum_comm]
      calc ∑ r' : Row nX nA, ∑ w ∈ zeroSet M r, Q M r r' * softmax (φ r') w
          = ∑ r' : Row nX nA, Q M r r' * ∑ w ∈ zeroSet M r, softmax (φ r') w := by
              refine Finset.sum_congr rfl (fun r' _ => (Finset.mul_sum _ _ _).symm)
        _ ≤ ∑ r' : Row nX nA, Q M r r' * (2 * VRow M φ r') := by
              refine Finset.sum_le_sum (fun r' _ => ?_)
              rcases eq_or_lt_of_le (Q_nonneg M r r') with hQ0 | hQpos
              · rw [← hQ0]; simp
              · have hsub : ∑ w ∈ zeroSet M r, softmax (φ r') w ≤ zeroMass M (softmaxRowwise φ) r' :=
                  Finset.sum_le_sum_of_subset_of_nonneg (zeroSet_mono M hQpos)
                    (fun w _ _ => softmax_nonneg M.hnX (φ r') w)
                exact mul_le_mul_of_nonneg_left (le_trans hsub (hε_le_2V r')) hQpos.le
        _ = 2 * ∑ r', Q M r r' * VRow M φ r' := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r' _ => by ring)
    have hfac : 0 ≤ rowWeight M r * VRow M φ r := mul_nonneg (rowWeight_pos M r).le (VRow_nonneg M φ r)
    have hsum := add_le_add hind_ce (hε_le_2V r)
    have hmul := mul_le_mul_of_nonneg_left hsum hfac
    linarith
  have hsum_ce : ∑ r : Row nX nA, condExp M φ (fun ω => rowWeight M r * VRow M φ r *
        (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r)) ≤
      2 * ((qGamma M)⁻¹ + 1) * ∑ r : Row nX nA, rowWeight M r * (VRow M φ r) ^ 2 := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Row nX nA))) (fun r _ => hrow_ce r)
    have hexpand : ∑ r : Row nX nA, 2 * rowWeight M r * VRow M φ r *
          ((∑ r', Q M r r' * VRow M φ r') + VRow M φ r) =
        2 * (∑ r : Row nX nA, ∑ r' : Row nX nA, rowWeight M r * Q M r r' * (VRow M φ r * VRow M φ r')) +
        2 * (∑ r : Row nX nA, rowWeight M r * (VRow M φ r) ^ 2) := by
      have hterm : ∀ r : Row nX nA,
          2 * rowWeight M r * VRow M φ r * ((∑ r', Q M r r' * VRow M φ r') + VRow M φ r) =
          2 * (∑ r' : Row nX nA, rowWeight M r * Q M r r' * (VRow M φ r * VRow M φ r')) +
          2 * (rowWeight M r * (VRow M φ r) ^ 2) := by
        intro r
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl (fun r' _ => by ring)
        · ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexpand] at h1
    have hcs := weighted_cs_contraction_scalar M (rowWeight M)
      (fun r => (rowWeight_pos M r).le) (rowWeight_Q_le M) (VRow M φ)
    linarith
  have hV_cs : ∑ r : Row nX nA, rowWeight M r * (VRow M φ r) ^ 2 ≤
      (nX : ℝ) * ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun r _ => ?_)
    have hcs := sum_sq_le_card_mul_sum_sq (zeroSet M r) (fun z => vBoundary M φ r z)
    have hcard : ((zeroSet M r).card : ℝ) ≤ (nX : ℝ) := by
      have h1 : (zeroSet M r).card ≤ Fintype.card (Fin nX) := Finset.card_le_univ _
      simpa [Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr h1
    have hsq_le : (VRow M φ r) ^ 2 ≤ (nX : ℝ) * ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2 := by
      have hnn : 0 ≤ ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2 := Finset.sum_nonneg (fun z _ => sq_nonneg _)
      exact le_trans hcs (mul_le_mul_of_nonneg_right hcard hnn)
    have hmul := mul_le_mul_of_nonneg_left hsq_le (rowWeight_pos M r).le
    linarith
  have hcomb : condExp M φ (fun ω => ∑ r : Row nX nA, rowWeight M r *
        ∑ z ∈ zeroSet M r, vBoundary M φ r z *
          (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z) ^ 2) ≤
      16 * ((qGamma M)⁻¹ + 1) * (nX : ℝ) * (stepSize M j) ^ 2 *
        ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2 := by
    have h1 := le_trans hce1 (mul_le_mul_of_nonneg_left hsum_ce (by positivity))
    have hq_pos : 0 ≤ 2 * ((qGamma M)⁻¹ + 1) := by have := qGamma_pos M; positivity
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV_cs hq_pos)
      (by positivity : 0 ≤ 8 * (stepSize M j) ^ 2)
    linarith
  have hmul_exp := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ Real.exp (4 * M.c) / 2)
  linarith

lemma BPot_condExp_diff_sq (M : TabularInstance nX nA) (j : ℕ) (φ : Logits nX nA)
    (hloc : ∀ r : Row nX nA, rowL1 (softmax (φ r)) (muStar M r) ≤
      ((1 - (qGamma M) ^ 3) / 4) * pMin M) :
    condExp M φ (fun ω => (BPot M (stepUpdate M j φ ω) - BPot M φ) ^ 2) ≤
      32 * (Fintype.card (Row nX nA) : ℝ) * Real.exp (8 * M.c) *
        (stepSize M j) ^ 2 * (BPot M φ) ^ 3 := by
  set κ := (1 - (qGamma M) ^ 3) / 4
  have hκ0 : 0 ≤ κ := by dsimp only [κ]; linarith [one_sub_qGamma_cube_pos M]
  have hκ1 : κ < 1 := by
    have hq0 : 0 < (qGamma M) ^ 3 := pow_pos (qGamma_pos M) 3
    dsimp only [κ]; linarith
  have hε_le_2B : ∀ r, zeroMass M (softmaxRowwise φ) r ≤ 2 * BPot M φ := fun r => by
    have h1 := (zeroMass_vs_VRow_on_loc M φ hκ0 hκ1 hloc r).2
    have hV0 := VRow_nonneg M φ r
    have hle_wV : VRow M φ r ≤ rowWeight M r * VRow M φ r := by nlinarith [rowWeight_ge_one M r]
    have hle_B : rowWeight M r * VRow M φ r ≤ BPot M φ :=
      Finset.single_le_sum (fun r' _ => mul_nonneg (rowWeight_pos M r').le (VRow_nonneg M φ r'))
        (Finset.mem_univ r)
    nlinarith
  have hpt : ∀ ω : StepOutcome nX nA, 0 < stepProb M φ ω →
      (BPot M (stepUpdate M j φ ω) - BPot M φ) ^ 2 ≤
      8 * (Fintype.card (Row nX nA) : ℝ) * Real.exp (8 * M.c) * (stepSize M j) ^ 2 *
        ∑ r : Row nX nA, (rowWeight M r * VRow M φ r) ^ 2 *
          (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r) := by
    intro ω hω
    have habs_diff : |BPot M (stepUpdate M j φ ω) - BPot M φ| ≤
        2 * Real.exp (4 * M.c) * stepSize M j *
          ∑ r : Row nX nA, rowWeight M r * VRow M φ r *
            (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r) := by
      unfold BPot VRow
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      calc |∑ r : Row nX nA, (rowWeight M r * ∑ z ∈ zeroSet M r, vBoundary M (stepUpdate M j φ ω) r z -
              rowWeight M r * ∑ z ∈ zeroSet M r, vBoundary M φ r z)|
          ≤ ∑ r : Row nX nA, |rowWeight M r * ∑ z ∈ zeroSet M r, vBoundary M (stepUpdate M j φ ω) r z -
              rowWeight M r * ∑ z ∈ zeroSet M r, vBoundary M φ r z| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Row nX nA, 2 * Real.exp (4 * M.c) * stepSize M j *
              (rowWeight M r * (∑ z ∈ zeroSet M r, vBoundary M φ r z) *
                (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r)) := by
            refine Finset.sum_le_sum (fun r _ => ?_)
            have hQ := stepProb_pos_Q_pos M φ ω hω r
            rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (rowWeight_pos M r)]
            have hsum_z : |∑ z ∈ zeroSet M r, (vBoundary M (stepUpdate M j φ ω) r z - vBoundary M φ r z)| ≤
                (∑ z ∈ zeroSet M r, vBoundary M φ r z) *
                  (2 * Real.exp (4 * M.c) * stepSize M j *
                    (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r)) := by
              rw [Finset.sum_mul]
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun z hz => ?_))
              have hdiff_v : vBoundary M (stepUpdate M j φ ω) r z - vBoundary M φ r z =
                  vBoundary M φ r z *
                    (Real.exp (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z) - 1) := by
                unfold vBoundary; classical simp only [hz, ↓reduceIte]
                rw [mul_sub, mul_one, mul_assoc, ← Real.exp_add]
                congr 2; ring_nf
              rw [hdiff_v, abs_mul, abs_of_nonneg (vBoundary_nonneg M φ r z)]
              have hexp := abs_exp_sub_one_le (abs_shiftedLogit_increment_le_4c M j φ ω r hQ hz)
              have habs := abs_shiftedLogit_increment_le M j φ ω r hQ hz
              have hle_e := le_trans hexp (mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le)
              have hmul := mul_le_mul_of_nonneg_left hle_e (vBoundary_nonneg M φ r z)
              linarith
            have hmul := mul_le_mul_of_nonneg_left hsum_z (rowWeight_pos M r).le
            linarith
        _ = _ := by
            refine Finset.sum_congr rfl (fun r _ => by ring)
    have hsq1 : (BPot M (stepUpdate M j φ ω) - BPot M φ) ^ 2 ≤
        4 * Real.exp (8 * M.c) * (stepSize M j) ^ 2 *
          (∑ r : Row nX nA, rowWeight M r * VRow M φ r *
            (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r)) ^ 2 := by
      have hsq := sq_le_sq' (by linarith [abs_nonneg (BPot M (stepUpdate M j φ ω) - BPot M φ)]) habs_diff
      rw [sq_abs] at hsq
      have hexp2 : (Real.exp (4 * M.c)) ^ 2 = Real.exp (8 * M.c) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      calc (BPot M (stepUpdate M j φ ω) - BPot M φ) ^ 2
          ≤ (2 * Real.exp (4 * M.c) * stepSize M j *
              ∑ r, rowWeight M r * VRow M φ r * (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r)) ^ 2 := hsq
        _ = 4 * (Real.exp (4 * M.c)) ^ 2 * (stepSize M j) ^ 2 *
              (∑ r, rowWeight M r * VRow M φ r * (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r)) ^ 2 := by ring
        _ = _ := by rw [hexp2]
    have hcs := sum_sq_le_card_mul_sum_sq (Finset.univ : Finset (Row nX nA))
      (fun r => rowWeight M r * VRow M φ r * (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r))
    simp only [Finset.card_univ] at hcs
    have hsum_sq : ∑ r : Row nX nA, (rowWeight M r * VRow M φ r *
          (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r)) ^ 2 ≤
        2 * ∑ r : Row nX nA, (rowWeight M r * VRow M φ r) ^ 2 *
          (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun r _ => ?_)
      have hiz_sq : (indZero M r (ω r).2) ^ 2 = indZero M r (ω r).2 := by
        unfold indZero; classical split_ifs <;> norm_num
      have hzm0 : 0 ≤ zeroMass M (softmaxRowwise φ) r :=
        zeroMass_nonneg M (fun r' y => softmax_nonneg M.hnX (φ r') y) r
      have hzm1 : zeroMass M (softmaxRowwise φ) r ≤ 1 :=
        zeroMass_le_one M (fun r' y => softmax_nonneg M.hnX (φ r') y)
          (fun r' => softmax_sum M.hnX (φ r')) r
      have hq2 : (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r) ^ 2 ≤
          2 * (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r) := by
        have h1 : (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r) ^ 2 ≤
            2 * ((indZero M r (ω r).2) ^ 2 + (zeroMass M (softmaxRowwise φ) r) ^ 2) := by
          nlinarith [sq_nonneg (indZero M r (ω r).2 - zeroMass M (softmaxRowwise φ) r)]
        nlinarith
      rw [mul_pow]
      have hmul := mul_le_mul_of_nonneg_left hq2 (sq_nonneg (rowWeight M r * VRow M φ r))
      linarith
    have hfac : 0 ≤ 4 * Real.exp (8 * M.c) * (stepSize M j) ^ 2 := by positivity
    have h1 := le_trans hcs (mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _))
    have h2 := le_trans hsq1 (mul_le_mul_of_nonneg_left h1 hfac)
    linarith
  have hce1 := condExp_mono M φ hpt
  rw [condExp_const_mul, condExp_sum] at hce1
  have hrow_ce : ∀ r : Row nX nA,
      condExp M φ (fun ω => (rowWeight M r * VRow M φ r) ^ 2 *
        (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r)) ≤
      4 * BPot M φ * (rowWeight M r * VRow M φ r) ^ 2 := by
    intro r
    rw [condExp_const_mul, condExp_add, condExp_const]
    have hind_ce : condExp M φ (fun ω => indZero M r (ω r).2) ≤ 2 * BPot M φ := by
      have hrw : (fun ω : StepOutcome nX nA => indZero M r (ω r).2) =
          fun ω => ∑ w ∈ zeroSet M r, indicator (ω r).2 w := by
        funext ω; exact (indZero_eq_sum_indicator M r (ω r).2).symm
      rw [hrw, condExp_sum]
      simp_rw [condExp_row_Y_indicator]
      rw [Finset.sum_comm]
      calc ∑ r' : Row nX nA, ∑ w ∈ zeroSet M r, Q M r r' * softmax (φ r') w
          = ∑ r' : Row nX nA, Q M r r' * ∑ w ∈ zeroSet M r, softmax (φ r') w := by
              refine Finset.sum_congr rfl (fun r' _ => (Finset.mul_sum _ _ _).symm)
        _ ≤ ∑ r' : Row nX nA, Q M r r' * (2 * BPot M φ) := by
              refine Finset.sum_le_sum (fun r' _ => ?_)
              rcases eq_or_lt_of_le (Q_nonneg M r r') with hQ0 | hQpos
              · rw [← hQ0]; simp
              · have hsub : ∑ w ∈ zeroSet M r, softmax (φ r') w ≤ zeroMass M (softmaxRowwise φ) r' :=
                  Finset.sum_le_sum_of_subset_of_nonneg (zeroSet_mono M hQpos)
                    (fun w _ _ => softmax_nonneg M.hnX (φ r') w)
                exact mul_le_mul_of_nonneg_left (le_trans hsub (hε_le_2B r')) hQpos.le
        _ = 2 * BPot M φ := by rw [← Finset.sum_mul, Q_sum M r, one_mul]
    have hsum := add_le_add hind_ce (hε_le_2B r)
    have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg (rowWeight M r * VRow M φ r))
    linarith
  have hsum_sq_le : ∑ r : Row nX nA, (rowWeight M r * VRow M φ r) ^ 2 ≤ (BPot M φ) ^ 2 := by
    have hterm : ∀ r : Row nX nA, (rowWeight M r * VRow M φ r) ^ 2 ≤
        (rowWeight M r * VRow M φ r) * BPot M φ := fun r => by
      have h0 : 0 ≤ rowWeight M r * VRow M φ r := mul_nonneg (rowWeight_pos M r).le (VRow_nonneg M φ r)
      have hle : rowWeight M r * VRow M φ r ≤ BPot M φ :=
        Finset.single_le_sum (fun r' _ => mul_nonneg (rowWeight_pos M r').le (VRow_nonneg M φ r'))
          (Finset.mem_univ r)
      nlinarith
    calc ∑ r : Row nX nA, (rowWeight M r * VRow M φ r) ^ 2
        ≤ ∑ r : Row nX nA, (rowWeight M r * VRow M φ r) * BPot M φ := Finset.sum_le_sum (fun r _ => hterm r)
      _ = (BPot M φ) ^ 2 := by rw [← Finset.sum_mul]; unfold BPot; ring
  have hsum_ce : ∑ r : Row nX nA, condExp M φ (fun ω => (rowWeight M r * VRow M φ r) ^ 2 *
        (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r)) ≤
      4 * (BPot M φ) ^ 3 := by
    calc ∑ r : Row nX nA, condExp M φ (fun ω => (rowWeight M r * VRow M φ r) ^ 2 *
            (indZero M r (ω r).2 + zeroMass M (softmaxRowwise φ) r))
        ≤ ∑ r : Row nX nA, 4 * BPot M φ * (rowWeight M r * VRow M φ r) ^ 2 :=
          Finset.sum_le_sum (fun r _ => hrow_ce r)
      _ = 4 * BPot M φ * ∑ r : Row nX nA, (rowWeight M r * VRow M φ r) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * BPot M φ * (BPot M φ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_sq_le (mul_nonneg (by norm_num) (BPot_nonneg M φ))
      _ = 4 * (BPot M φ) ^ 3 := by ring
  have hfac : 0 ≤ 8 * (Fintype.card (Row nX nA) : ℝ) * Real.exp (8 * M.c) * (stepSize M j) ^ 2 := by
    positivity
  have hfinal := le_trans hce1 (mul_le_mul_of_nonneg_left hsum_ce hfac)
  linarith

-- Combined cubic drift on BPot(φ)^2
lemma BPot_sq_condExp_drift (M : TabularInstance nX nA) (j : ℕ) (φ : Logits nX nA)
    (hloc : ∀ r : Row nX nA, rowL1 (softmax (φ r)) (muStar M r) ≤
      ((1 - (qGamma M) ^ 3) / 4) * pMin M)
    (hj1 : 8 * Real.exp (4 * M.c) * ((qGamma M)⁻¹ + 1) * (nX : ℝ) * stepSize M j ≤
      (1 - (qGamma M) ^ 3) / 4)
    (hj2 : 32 * (Fintype.card (Row nX nA) : ℝ) * Real.exp (8 * M.c) * stepSize M j ≤
      (1 - (qGamma M) ^ 3) / (4 * (nX : ℝ) * totalWeight M)) :
    condExp M φ (fun ω => (BPot M (stepUpdate M j φ ω)) ^ 2) ≤
      (BPot M φ) ^ 2 -
        ((1 - (qGamma M) ^ 3) / (4 * (nX : ℝ) * totalWeight M)) * stepSize M j * (BPot M φ) ^ 3 := by
  set c3 := (1 - (qGamma M) ^ 3) / (4 * (nX : ℝ) * totalWeight M)
  have h1_drift : condExp M φ (fun ω => BPot M (stepUpdate M j φ ω) - BPot M φ) ≤
      -c3 * stepSize M j * (BPot M φ) ^ 2 := by
    have hpt : ∀ ω : StepOutcome nX nA, 0 < stepProb M φ ω →
        BPot M (stepUpdate M j φ ω) - BPot M φ ≤
          (∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, vBoundary M φ r z *
            (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z)) +
          (Real.exp (4 * M.c) / 2) *
            ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, vBoundary M φ r z *
              (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z) ^ 2 := by
      intro ω hω
      unfold BPot VRow
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun r _ => ?_)
      have hQ := stepProb_pos_Q_pos M φ ω hω r
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hrew : rowWeight M r * (∑ z ∈ zeroSet M r, vBoundary M φ r z *
            (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z)) +
          Real.exp (4 * M.c) / 2 * (rowWeight M r * ∑ z ∈ zeroSet M r, vBoundary M φ r z *
            (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z) ^ 2) =
          rowWeight M r * ∑ z ∈ zeroSet M r, (vBoundary M φ r z *
            (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z) +
            Real.exp (4 * M.c) / 2 * (vBoundary M φ r z *
              (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z) ^ 2)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun z hz => ?_)) (rowWeight_pos M r).le
      have hdiff_v : vBoundary M (stepUpdate M j φ ω) r z - vBoundary M φ r z =
          vBoundary M φ r z *
            (Real.exp (shiftedLogit M (stepUpdate M j φ ω) r z - shiftedLogit M φ r z) - 1) := by
        unfold vBoundary; classical simp only [hz, ↓reduceIte]
        rw [mul_sub, mul_one, mul_assoc, ← Real.exp_add]
        congr 2; ring_nf
      rw [hdiff_v]
      have hq := exp_sub_one_quad (by linarith [M.hc_pos] : 0 ≤ 4 * M.c)
        (abs_shiftedLogit_increment_le_4c M j φ ω r hQ hz)
      have hmul := mul_le_mul_of_nonneg_left hq (vBoundary_nonneg M φ r z)
      linarith
    have hce := condExp_mono M φ hpt
    rw [condExp_add, condExp_const_mul] at hce
    have hfo := BPot_condExp_first_order M j φ hloc
    have hso := BPot_condExp_second_order M j φ hloc
    have hsum_v_nonneg : 0 ≤ ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2 :=
      Finset.sum_nonneg (fun r _ => mul_nonneg (rowWeight_pos M r).le (Finset.sum_nonneg (fun z _ => sq_nonneg _)))
    have hso_le : 8 * Real.exp (4 * M.c) * ((qGamma M)⁻¹ + 1) * (nX : ℝ) * (stepSize M j) ^ 2 *
          ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2 ≤
        ((1 - (qGamma M) ^ 3) / 4) * stepSize M j *
          ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hj1 (stepSize_nonneg M j)
      have h2 := mul_le_mul_of_nonneg_right h1 hsum_v_nonneg
      linarith
    -- Relate (BPot φ)^2 to ∑ r, w_r ∑ z, v_{r,z}^2
    have hB_sq : (BPot M φ) ^ 2 ≤
        ((nX : ℝ) * totalWeight M) *
          ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2 := by
      have hwcs := weighted_cauchy_schwarz_finset Finset.univ (rowWeight M) (VRow M φ)
        (fun r _ => (rowWeight_pos M r).le)
      have hV_cs : ∑ r : Row nX nA, rowWeight M r * (VRow M φ r) ^ 2 ≤
          (nX : ℝ) * ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun r _ => ?_)
        have hcs := sum_sq_le_card_mul_sum_sq (zeroSet M r) (fun z => vBoundary M φ r z)
        have hcard : ((zeroSet M r).card : ℝ) ≤ (nX : ℝ) := by
          have h1 : (zeroSet M r).card ≤ Fintype.card (Fin nX) := Finset.card_le_univ _
          simpa [Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr h1
        have hnn : 0 ≤ ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2 := Finset.sum_nonneg (fun z _ => sq_nonneg _)
        have hmul := mul_le_mul_of_nonneg_left (le_trans hcs (mul_le_mul_of_nonneg_right hcard hnn))
          (rowWeight_pos M r).le
        unfold VRow
        linarith
      have h1 : (BPot M φ) ^ 2 ≤ totalWeight M *
          ((nX : ℝ) * ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2) :=
        le_trans hwcs (mul_le_mul_of_nonneg_left hV_cs (totalWeight_pos M).le)
      linarith
    have hc3_nonneg : 0 ≤ c3 * stepSize M j := by
      have hq3 := one_sub_qGamma_cube_pos M
      have hnX : (0 : ℝ) < (nX : ℝ) := Nat.cast_pos.mpr M.hnX
      have hW := totalWeight_pos M
      have ha := stepSize_nonneg M j
      dsimp only [c3]; positivity
    have hc3_mul := mul_le_mul_of_nonneg_left hB_sq hc3_nonneg
    have hc3_alg : c3 * stepSize M j * (((nX : ℝ) * totalWeight M) *
        ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2) =
        ((1 - (qGamma M) ^ 3) / 4) * stepSize M j *
          ∑ r : Row nX nA, rowWeight M r * ∑ z ∈ zeroSet M r, (vBoundary M φ r z) ^ 2 := by
      have hnX : (nX : ℝ) ≠ 0 := (Nat.cast_pos.mpr M.hnX).ne'
      have hW : totalWeight M ≠ 0 := (totalWeight_pos M).ne'
      dsimp only [c3]; field_simp [hnX, hW]
    linarith
  have h2_sq := BPot_condExp_diff_sq M j φ hloc
  have h2_le : condExp M φ (fun ω => (BPot M (stepUpdate M j φ ω) - BPot M φ) ^ 2) ≤
      c3 * stepSize M j * (BPot M φ) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right hj2 (stepSize_nonneg M j)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (BPot_nonneg M φ) 3)
    dsimp only [c3] at h2 ⊢
    linarith
  have hexp_sq : condExp M φ (fun ω => (BPot M (stepUpdate M j φ ω)) ^ 2) =
      (BPot M φ) ^ 2 +
      2 * BPot M φ * condExp M φ (fun ω => BPot M (stepUpdate M j φ ω) - BPot M φ) +
      condExp M φ (fun ω => (BPot M (stepUpdate M j φ ω) - BPot M φ) ^ 2) := by
    have hrw : (fun ω : StepOutcome nX nA => (BPot M (stepUpdate M j φ ω)) ^ 2) =
        fun ω => (BPot M φ) ^ 2 +
          2 * BPot M φ * (BPot M (stepUpdate M j φ ω) - BPot M φ) +
          (BPot M (stepUpdate M j φ ω) - BPot M φ) ^ 2 := by
      funext ω; ring
    rw [hrw, condExp_add, condExp_add, condExp_const, condExp_const_mul]
  rw [hexp_sq]
  have hmul_1 := mul_le_mul_of_nonneg_left h1_drift (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (BPot_nonneg M φ))
  linarith

-- Elementary deterministic scalar cubic recursion
lemma scalar_cubic_recursion {y α : ℕ → ℝ} {c3 : ℝ} {m k : ℕ}
    (hc3 : 0 < c3) (hmk : m ≤ k)
    (hy0 : ∀ j, m ≤ j → j ≤ k → 0 ≤ y j)
    (hα0 : ∀ j, m ≤ j → j < k → 0 ≤ α j)
    (hrec : ∀ j, m ≤ j → j < k → y (j + 1) ≤ y j - c3 * α j * (y j * Real.sqrt (y j)))
    (hsum_pos : 0 < ∑ j ∈ Finset.Ico m k, α j) :
    y k ≤ 4 / (c3 ^ 2 * (∑ j ∈ Finset.Ico m k, α j) ^ 2) := by
  rcases eq_or_lt_of_le (hy0 k hmk le_rfl) with hyk0 | hyk_pos
  · rw [← hyk0]; positivity
  · -- Show y j > 0 for all j ∈ [m, k] by downward induction
    have hy_anti : ∀ j, m ≤ j → j < k → y (j + 1) ≤ y j := fun j hmj hjk => by
      have h1 := hrec j hmj hjk
      have hnn : 0 ≤ c3 * α j * (y j * Real.sqrt (y j)) :=
        mul_nonneg (mul_nonneg hc3.le (hα0 j hmj hjk))
          (mul_nonneg (hy0 j hmj (le_of_lt hjk)) (Real.sqrt_nonneg _))
      linarith
    have hy_pos : ∀ j, m ≤ j → j ≤ k → 0 < y j := by
      intro j hmj hjk
      suffices ∀ d, d ≤ k - j → 0 < y (k - d) by
        have := this (k - j) le_rfl
        rwa [Nat.sub_sub_self hjk] at this
      intro d
      induction d with
      | zero => intro _; simpa using hyk_pos
      | succ d ih =>
          intro hd
          have h1 : k - (d + 1) + 1 = k - d := by omega
          have h2 : m ≤ k - (d + 1) := by omega
          have h3 : k - (d + 1) < k := by omega
          have hle := hy_anti (k - (d + 1)) h2 h3
          rw [h1] at hle
          exact lt_of_lt_of_le (ih (by omega)) hle
    -- Telescoping bound on 1 / √(y j)
    have hstep : ∀ j, m ≤ j → j < k →
        1 / Real.sqrt (y j) + (c3 / 2) * α j ≤ 1 / Real.sqrt (y (j + 1)) := by
      intro j hmj hjk
      have hyj : 0 < y j := hy_pos j hmj (le_of_lt hjk)
      have hyj1 : 0 < y (j + 1) := hy_pos (j + 1) (le_trans hmj (Nat.le_succ j)) hjk
      set u := c3 * α j * Real.sqrt (y j)
      have hu0 : 0 ≤ u := mul_nonneg (mul_nonneg hc3.le (hα0 j hmj hjk)) (Real.sqrt_nonneg _)
      have hrec_eq : y (j + 1) ≤ y j * (1 - u) := by
        have := hrec j hmj hjk; dsimp only [u]; linarith
      have hu1 : u < 1 := by
        by_contra hge; push_neg at hge
        have : y j * (1 - u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hyj.le (by linarith)
        linarith
      have hsq_le : Real.sqrt (y (j + 1)) ≤ Real.sqrt (y j) * Real.sqrt (1 - u) := by
        rw [← Real.sqrt_mul hyj.le]
        exact Real.sqrt_le_sqrt hrec_eq
      have hinv_le : 1 / (Real.sqrt (y j) * Real.sqrt (1 - u)) ≤ 1 / Real.sqrt (y (j + 1)) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr hyj1) hsq_le
      have hge := inv_sqrt_one_sub_ge hu0 hu1
      have hsqj : 0 < Real.sqrt (y j) := Real.sqrt_pos.mpr hyj
      have hmul := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ 1 / Real.sqrt (y j))
      have hrew1 : 1 / Real.sqrt (y j) * (1 + u / 2) = 1 / Real.sqrt (y j) + (c3 / 2) * α j := by
        dsimp only [u]; field_simp [hsqj.ne']
      have hrew2 : 1 / Real.sqrt (y j) * (1 / Real.sqrt (1 - u)) =
          1 / (Real.sqrt (y j) * Real.sqrt (1 - u)) := by ring
      linarith
    have htele : ∀ n, m ≤ n → n ≤ k →
        1 / Real.sqrt (y m) + (c3 / 2) * ∑ j ∈ Finset.Ico m n, α j ≤ 1 / Real.sqrt (y n) := by
      intro n hmn
      induction n, hmn using Nat.le_induction with
      | base => intro _; simp
      | succ n hmn ih =>
          intro hnk
          rw [Finset.sum_Ico_succ_top hmn, mul_add]
          have h1 := ih (le_trans (Nat.le_succ n) hnk)
          have h2 := hstep n hmn hnk
          linarith
    have hfinal := htele k hmk le_rfl
    have hinv_ge : (c3 / 2) * ∑ j ∈ Finset.Ico m k, α j ≤ 1 / Real.sqrt (y k) := by
      have h0 : 0 ≤ 1 / Real.sqrt (y m) := by positivity
      linarith
    have hsqk : 0 < Real.sqrt (y k) := Real.sqrt_pos.mpr hyk_pos
    have hlhs_pos : 0 < (c3 / 2) * ∑ j ∈ Finset.Ico m k, α j := mul_pos (by positivity) hsum_pos
    have hsq := sq_le_sq' (by linarith) hinv_ge
    rw [div_pow, one_pow, Real.sq_sqrt hyk_pos.le] at hsq
    have hmul := (le_div_iff₀ hyk_pos).mp hsq
    have hden_pos : 0 < c3 ^ 2 * (∑ j ∈ Finset.Ico m k, α j) ^ 2 := by positivity
    rw [le_div_iff₀ hden_pos]
    linarith [show ((c3 / 2) * ∑ j ∈ Finset.Ico m k, α j) ^ 2 * y k =
      y k * (c3 ^ 2 * (∑ j ∈ Finset.Ico m k, α j) ^ 2) / 4 by ring]

-- Stopping event StillGood
def StillGood (M : TabularInstance nX nA) (δ : ℝ) (m : ℕ) {j : ℕ} (p : Path nX nA j) : Prop :=
  ∀ i : ℕ, ∀ hij : i ≤ j, m ≤ i → ∀ r : Row nX nA, rowL1 (muAt M (prefixPath hij p) r) (muStar M r) ≤ δ

lemma StillGood_step_imp (M : TabularInstance nX nA) (δ : ℝ) (m : ℕ) {j : ℕ}
    (h : Path nX nA j) (ω : StepOutcome nX nA)
    (hg : StillGood M δ m (j := j + 1) (h, ω)) : StillGood M δ m h := by
  intro i hij hmi r
  have := hg i (Nat.le_succ_of_le hij) hmi r
  rwa [prefixPath_step hij h ω] at this

lemma StillGood_self_loc (M : TabularInstance nX nA) (δ : ℝ) {m j : ℕ} (hmj : m ≤ j)
    (p : Path nX nA j) (hg : StillGood M δ m p) (r : Row nX nA) :
    rowL1 (softmax (phiAt M p r)) (muStar M r) ≤ δ := by
  have := hg j le_rfl hmj r
  rwa [prefixPath_self] at this

lemma not_StillGood_iff_BadLoc (M : TabularInstance nX nA) (δ : ℝ) (k : ℕ) (p : Path nX nA k) :
    ¬ StillGood M δ (k / 4) p ↔ BadLocEvent M δ k p := by
  unfold StillGood BadLocEvent
  push_neg
  rfl

-- Helper: stepSize M j ≤ C for all j ≥ J
lemma exists_stepSize_le (M : TabularInstance nX nA) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j ≥ J, stepSize M j ≤ ε := by
  have hb0 : 0 < M.b := by linarith [M.hb_gt]
  have hcpos : 0 < M.c := M.hc_pos
  set J := Nat.ceil ((M.c / ε) ^ (1 / M.b)) + 1
  refine ⟨J, fun j hj => ?_⟩
  have hj_ge : (M.c / ε) ^ (1 / M.b) ≤ (j + 1 : ℝ) := by
    have h1 : Nat.ceil ((M.c / ε) ^ (1 / M.b)) ≤ j + 1 := by dsimp only [J] at hj; omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hpow : M.c / ε ≤ (j + 1 : ℝ) ^ M.b := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hj_ge hb0.le
    rw [← Real.rpow_mul (by positivity : 0 ≤ M.c / ε)] at h1
    have hmul : 1 / M.b * M.b = 1 := by field_simp [hb0.ne']
    rw [hmul, Real.rpow_one] at h1
    exact h1
  unfold stepSize
  have hpos : (0 : ℝ) < (j + 1 : ℝ) := by positivity
  rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hpos M.b)]
  have hmul := (div_le_iff₀ hε).mp hpow
  linarith

-- Proposition 3: Sharp zero-entry upper bound
theorem zero_entry_upper_bound_sq (M : TabularInstance nX nA) :
    IsBigO (fun k => expAt M k (fun p => ∑ r : Row nX nA, (zeroMass M (muAt M p) r) ^ 2))
      (fun k => (k : ℝ) ^ (-(2 * (1 - M.b)))) := by
  set κ := (1 - (qGamma M) ^ 3) / 4
  have hκ0 : 0 < κ := by dsimp only [κ]; linarith [one_sub_qGamma_cube_pos M]
  have hκ1 : κ < 1 := by
    have hq0 : 0 < (qGamma M) ^ 3 := pow_pos (qGamma_pos M) 3
    dsimp only [κ]; linarith
  set δ₁ := κ * pMin M
  have hδ₁ : 0 < δ₁ := mul_pos hκ0 (pMin_pos M)
  set c3 := (1 - (qGamma M) ^ 3) / (4 * (nX : ℝ) * totalWeight M)
  have hc3 : 0 < c3 := by
    have hq3 := one_sub_qGamma_cube_pos M
    have hnX : (0 : ℝ) < (nX : ℝ) := Nat.cast_pos.mpr M.hnX
    have hW := totalWeight_pos M
    dsimp only [c3]; positivity
  have hNpos : (0 : ℝ) < (Fintype.card (Row nX nA) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact_mod_cast Nat.mul_pos M.hnX M.hnA
  have hα_thr1 : 0 < ((1 - (qGamma M) ^ 3) / 4) /
      (8 * Real.exp (4 * M.c) * ((qGamma M)⁻¹ + 1) * (nX : ℝ)) := by
    have hq3 := one_sub_qGamma_cube_pos M
    have hq := qGamma_pos M
    have hnX : (0 : ℝ) < (nX : ℝ) := Nat.cast_pos.mpr M.hnX
    positivity
  have hα_thr2 : 0 < c3 / (32 * (Fintype.card (Row nX nA) : ℝ) * Real.exp (8 * M.c)) := by
    positivity
  rcases exists_stepSize_le M hα_thr1 with ⟨J1, hJ1⟩
  rcases exists_stepSize_le M hα_thr2 with ⟨J2, hJ2⟩
  rcases high_prob_localization_superPolySmall M hδ₁ (2 * (1 - M.b)) 1 one_pos with ⟨K_loc, hK_loc⟩
  set K := max 16 (max K_loc (4 * max J1 J2 + 4))
  set C_main := 4 * (Fintype.card (Row nX nA) : ℝ) * (64 / (9 * M.c ^ 2 * c3 ^ 2)) +
    (Fintype.card (Row nX nA) : ℝ)
  have hcpos := M.hc_pos
  have hC_main : 0 < C_main := by dsimp only [C_main]; positivity
  refine ⟨C_main, hC_main, K, fun k hk => ?_⟩
  have hk16 : 16 ≤ k := le_trans (le_max_left _ _) hk
  have hk_loc : K_loc ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk_J : 4 * max J1 J2 + 4 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 16) hk16)
  -- Define stopped process X_j(p) = BPot(φ_j) * 1_{StillGood δ₁ (k/4)} and y_j = E[X_j^2]
  let X : ∀ j : ℕ, Path nX nA j → ℝ := fun j p =>
    letI : Decidable (StillGood M δ₁ (k / 4) p) := Classical.propDecidable _
    if StillGood M δ₁ (k / 4) p then BPot M (phiAt M p) else 0
  let y : ℕ → ℝ := fun j => expAt M j (fun p => (X j p) ^ 2)
  have hrec : ∀ j, k / 4 ≤ j → j < k →
      y (j + 1) ≤ y j - c3 * stepSize M j * (y j * Real.sqrt (y j)) := by
    intro j hkj hjk
    have hj_ge1 : J1 ≤ j := by omega
    have hj_ge2 : J2 ≤ j := by omega
    have hj1_le : 8 * Real.exp (4 * M.c) * ((qGamma M)⁻¹ + 1) * (nX : ℝ) * stepSize M j ≤
        (1 - (qGamma M) ^ 3) / 4 := by
      have h1 := hJ1 j hj_ge1
      have hden : 0 < 8 * Real.exp (4 * M.c) * ((qGamma M)⁻¹ + 1) * (nX : ℝ) := by
        have hq := qGamma_pos M
        have hnX : (0 : ℝ) < (nX : ℝ) := Nat.cast_pos.mpr M.hnX
        positivity
      have hmul := (le_div_iff₀ hden).mp h1
      linarith
    have hj2_le : 32 * (Fintype.card (Row nX nA) : ℝ) * Real.exp (8 * M.c) * stepSize M j ≤ c3 := by
      have h1 := hJ2 j hj_ge2
      have hden : 0 < 32 * (Fintype.card (Row nX nA) : ℝ) * Real.exp (8 * M.c) := by positivity
      have hmul := (le_div_iff₀ hden).mp h1
      linarith
    -- Step 1: E[X_{j+1}^2] ≤ E[X_j^2 - c3 α_j X_j^3]
    have hstep1 : y (j + 1) ≤ y j - c3 * stepSize M j * expAt M j (fun h => (X j h) ^ 3) := by
      dsimp only [y]
      rw [expAt_step]
      have hcond : ∀ h : Path nX nA j,
          condExp M (phiAt M h) (fun ω => (X (j + 1) (h, ω)) ^ 2) ≤
            (X j h) ^ 2 - c3 * stepSize M j * (X j h) ^ 3 := by
        intro h
        by_cases hgood : StillGood M δ₁ (k / 4) h
        · have hX_h : X j h = BPot M (phiAt M h) := by dsimp only [X]; simp [hgood]
          rw [hX_h]
          have hpt_ω : ∀ ω : StepOutcome nX nA, 0 < stepProb M (phiAt M h) ω →
              (X (j + 1) (h, ω)) ^ 2 ≤ (BPot M (stepUpdate M j (phiAt M h) ω)) ^ 2 := by
            intro ω _
            dsimp only [X]
            split_ifs
            · exact le_rfl
            · simp only [zero_pow (by norm_num : 2 ≠ 0)]; exact sq_nonneg _
          have hloc_h : ∀ r : Row nX nA, rowL1 (softmax (phiAt M h r)) (muStar M r) ≤
              ((1 - (qGamma M) ^ 3) / 4) * pMin M :=
            StillGood_self_loc M δ₁ hkj h hgood
          exact le_trans (condExp_mono M (phiAt M h) hpt_ω)
            (BPot_sq_condExp_drift M j (phiAt M h) hloc_h hj1_le hj2_le)
        · have hX_h : X j h = 0 := by dsimp only [X]; simp [hgood]
          rw [hX_h]
          have hX_next : ∀ ω : StepOutcome nX nA, X (j + 1) (h, ω) = 0 := by
            intro ω
            have hnot : ¬ StillGood M δ₁ (k / 4) (j := j + 1) (h, ω) := fun hg =>
              hgood (StillGood_step_imp M δ₁ (k / 4) h ω hg)
            dsimp only [X]
            exact if_neg hnot
          simp [hX_next, condExp_const]
      have hexp := expAt_mono M j (fun h _ => hcond h)
      rw [expAt_sub, expAt_const_mul] at hexp
      exact hexp
    -- Step 2: Jensen E[X_j^3] ≥ y_j * √(y_j)
    have hjen : y j * Real.sqrt (y j) ≤ expAt M j (fun h => (X j h) ^ 3) := by
      have hX0 : ∀ h ∈ (Finset.univ : Finset (Path nX nA j)), 0 ≤ X j h := fun h _ => by
        dsimp only [X]; split_ifs
        · exact BPot_nonneg M (phiAt M h)
        · exact le_rfl
      exact jensen_cube_sq Finset.univ (pathProb M) (X j)
        (fun h _ => pathProb_nonneg M h) (pathProb_sum M j) hX0
    have hmul := mul_le_mul_of_nonneg_left hjen (mul_nonneg hc3.le (stepSize_nonneg M j))
    linarith
  -- Lower bound ∑_{Ico (k/4) k} α_j ≥ (3c/4) k^(1-b)
  have hsum_α_ge : (3 * M.c / 4) * (k : ℝ) ^ (1 - M.b) ≤
      ∑ j ∈ Finset.Ico (k / 4) k, stepSize M j := by
    have hk4_le : k / 4 ≤ k := by omega
    have hsub := Gamma_sub_ge M hk4_le
    have hGdiff : Gamma M k - Gamma M (k / 4) = ∑ j ∈ Finset.Ico (k / 4) k, stepSize M j := by
      unfold Gamma
      have := Finset.sum_range_add_sum_Ico (fun j => stepSize M j) hk4_le
      linarith
    rw [← hGdiff]
    have hcard : (3 : ℝ) * (k : ℝ) / 4 ≤ ((k - k / 4 : ℕ) : ℝ) := by
      have hnat : 3 * k ≤ 4 * (k - k / 4) := by omega
      have hreal : (3 : ℝ) * (k : ℝ) ≤ 4 * ((k - k / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hrew_k : (k : ℝ) * (k : ℝ) ^ (-M.b) = (k : ℝ) ^ (1 - M.b) := by
      have heq : (1 : ℝ) + -M.b = 1 - M.b := by ring
      rw [← heq, Real.rpow_one_add' hkpos.le (by linarith [M.hb_lt])]
    have hlhs : (3 * M.c / 4) * (k : ℝ) ^ (1 - M.b) =
        M.c * (3 * (k : ℝ) / 4) * (k : ℝ) ^ (-M.b) := by rw [← hrew_k]; ring
    have h1 := mul_le_mul_of_nonneg_left hcard hcpos.le
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hkpos.le (-M.b))
    linarith
  have hsum_α_pos : 0 < ∑ j ∈ Finset.Ico (k / 4) k, stepSize M j :=
    lt_of_lt_of_le (mul_pos (by positivity) (Real.rpow_pos_of_pos hkpos _)) hsum_α_ge
  have hyk_le : y k ≤ (64 / (9 * M.c ^ 2 * c3 ^ 2)) * (k : ℝ) ^ (-(2 * (1 - M.b))) := by
    have hcub := scalar_cubic_recursion hc3 (by omega : k / 4 ≤ k)
      (fun j _ _ => expAt_nonneg M j (fun _ _ => sq_nonneg _))
      (fun j _ _ => stepSize_nonneg M j) hrec hsum_α_pos
    have hsq_ge : ((3 * M.c / 4) * (k : ℝ) ^ (1 - M.b)) ^ 2 ≤
        (∑ j ∈ Finset.Ico (k / 4) k, stepSize M j) ^ 2 := by
      have h0 : 0 ≤ (3 * M.c / 4) * (k : ℝ) ^ (1 - M.b) :=
        mul_nonneg (by linarith) (Real.rpow_nonneg hkpos.le _)
      exact sq_le_sq' (by linarith only [h0, hsum_α_pos]) hsum_α_ge
    have hden_ge : (9 * M.c ^ 2 * c3 ^ 2 / 16) * (k : ℝ) ^ (2 * (1 - M.b)) ≤
        c3 ^ 2 * (∑ j ∈ Finset.Ico (k / 4) k, stepSize M j) ^ 2 := by
      have hrpow_sq : ((k : ℝ) ^ (1 - M.b)) ^ 2 = (k : ℝ) ^ (2 * (1 - M.b)) := by
        rw [← Real.rpow_natCast ((k : ℝ) ^ (1 - M.b)) 2, ← Real.rpow_mul hkpos.le]
        congr 1; push_cast; ring
      have hmul := mul_le_mul_of_nonneg_left hsq_ge (sq_nonneg c3)
      rw [mul_pow, hrpow_sq] at hmul
      linarith
    have hden_pos : 0 < (9 * M.c ^ 2 * c3 ^ 2 / 16) * (k : ℝ) ^ (2 * (1 - M.b)) := by
      have := Real.rpow_pos_of_pos hkpos (2 * (1 - M.b)); positivity
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) hden_pos hden_ge
    have halg : 4 / ((9 * M.c ^ 2 * c3 ^ 2 / 16) * (k : ℝ) ^ (2 * (1 - M.b))) =
        (64 / (9 * M.c ^ 2 * c3 ^ 2)) * (k : ℝ) ^ (-(2 * (1 - M.b))) := by
      rw [Real.rpow_neg hkpos.le]
      have hp : (k : ℝ) ^ (2 * (1 - M.b)) ≠ 0 := (Real.rpow_pos_of_pos hkpos _).ne'
      field_simp [hcpos.ne', hc3.ne', hp]; ring
    linarith
  -- Combine good event (≤ 4 N X_k^2) and bad event (≤ N * 1_{BadLocEvent})
  have hpt_k : ∀ p : Path nX nA k, 0 < pathProb M p →
      (∑ r : Row nX nA, (zeroMass M (muAt M p) r) ^ 2) ≤
        4 * (Fintype.card (Row nX nA) : ℝ) * (X k p) ^ 2 +
        (Fintype.card (Row nX nA) : ℝ) * (by classical exact if BadLocEvent M δ₁ k p then 1 else 0) := by
    intro p _
    classical
    by_cases hgood : StillGood M δ₁ (k / 4) p
    · have hnotbad : ¬ BadLocEvent M δ₁ k p := fun hb =>
        ((not_StillGood_iff_BadLoc M δ₁ k p).mpr hb) hgood
      simp only [hnotbad, ↓reduceIte, mul_zero, add_zero]
      have hX_eq : X k p = BPot M (phiAt M p) := by dsimp only [X]; simp [hgood]
      rw [hX_eq]
      have hloc_p := StillGood_self_loc M δ₁ (by omega : k / 4 ≤ k) p hgood
      have hterm : ∀ r : Row nX nA, (zeroMass M (muAt M p) r) ^ 2 ≤ 4 * (BPot M (phiAt M p)) ^ 2 := by
        intro r
        have h1 : zeroMass M (muAt M p) r ≤ 2 * BPot M (phiAt M p) := by
          have hhi := (zeroMass_vs_VRow_on_loc M (phiAt M p) hκ0.le hκ1 hloc_p r).2
          have hV0 := VRow_nonneg M (phiAt M p) r
          have hle_wV : VRow M (phiAt M p) r ≤ rowWeight M r * VRow M (phiAt M p) r := by
            nlinarith [rowWeight_ge_one M r]
          have hle_B : rowWeight M r * VRow M (phiAt M p) r ≤ BPot M (phiAt M p) :=
            Finset.single_le_sum (fun r' _ => mul_nonneg (rowWeight_pos M r').le (VRow_nonneg M (phiAt M p) r'))
              (Finset.mem_univ r)
          unfold muAt; nlinarith
        have hzm0 : 0 ≤ zeroMass M (muAt M p) r :=
          zeroMass_nonneg M (μ := muAt M p) (fun r' y => softmax_nonneg M.hnX (phiAt M p r') y) r
        have hsq := sq_le_sq' (by linarith only [hzm0, BPot_nonneg M (phiAt M p)]) h1
        linarith only [hsq]
      calc ∑ r : Row nX nA, (zeroMass M (muAt M p) r) ^ 2
          ≤ ∑ _r : Row nX nA, 4 * (BPot M (phiAt M p)) ^ 2 := Finset.sum_le_sum (fun r _ => hterm r)
        _ = 4 * (Fintype.card (Row nX nA) : ℝ) * (BPot M (phiAt M p)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    · have hbad : BadLocEvent M δ₁ k p := (not_StillGood_iff_BadLoc M δ₁ k p).mp hgood
      simp only [hbad, ↓reduceIte, mul_one]
      have h1 : ∑ r : Row nX nA, (zeroMass M (muAt M p) r) ^ 2 ≤ (Fintype.card (Row nX nA) : ℝ) := by
        calc ∑ r : Row nX nA, (zeroMass M (muAt M p) r) ^ 2
            ≤ ∑ _r : Row nX nA, (1 : ℝ) := by
              refine Finset.sum_le_sum (fun r _ => ?_)
              have h0 : 0 ≤ zeroMass M (muAt M p) r :=
                zeroMass_nonneg M (μ := muAt M p) (fun r' y => softmax_nonneg M.hnX (phiAt M p r') y) r
              have hle : zeroMass M (muAt M p) r ≤ 1 :=
                zeroMass_le_one M (μ := muAt M p) (fun r' y => softmax_nonneg M.hnX (phiAt M p r') y)
                  (fun r' => softmax_sum M.hnX (phiAt M p r')) r
              nlinarith only [h0, hle]
          _ = (Fintype.card (Row nX nA) : ℝ) := by simp
      have hnn : 0 ≤ 4 * (Fintype.card (Row nX nA) : ℝ) * (X k p) ^ 2 := by positivity
      linarith
  have hexp := expAt_mono M k hpt_k
  rw [expAt_add, expAt_const_mul, expAt_const_mul] at hexp
  have hbad_le : probAt M k (BadLocEvent M δ₁ k) ≤ 1 * (k : ℝ) ^ (-(2 * (1 - M.b))) :=
    hK_loc k hk_loc
  change expAt M k (fun p => ∑ r : Row nX nA, (zeroMass M (muAt M p) r) ^ 2) ≤
    4 * (Fintype.card (Row nX nA) : ℝ) * y k +
    (Fintype.card (Row nX nA) : ℝ) * probAt M k (BadLocEvent M δ₁ k) at hexp
  have h1 := mul_le_mul_of_nonneg_left hyk_le (by positivity : 0 ≤ 4 * (Fintype.card (Row nX nA) : ℝ))
  have h2 := mul_le_mul_of_nonneg_left hbad_le hNpos.le
  dsimp only [C_main]
  linarith

lemma zero_entry_upper_bound_lin (M : TabularInstance nX nA) :
    IsBigO (fun k => expAt M k (fun p => ∑ r : Row nX nA, zeroMass M (muAt M p) r))
      (fun k => (k : ℝ) ^ (-(1 - M.b))) := by
  rcases zero_entry_upper_bound_sq M with ⟨C, hC, K, hK⟩
  have hNpos : (0 : ℝ) < (Fintype.card (Row nX nA) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact_mod_cast Nat.mul_pos M.hnX M.hnA
  refine ⟨Real.sqrt ((Fintype.card (Row nX nA) : ℝ) * C), Real.sqrt_pos.mpr (mul_pos hNpos hC),
    max 1 K, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hsq_exp : (expAt M k (fun p => ∑ r : Row nX nA, zeroMass M (muAt M p) r)) ^ 2 ≤
      (Fintype.card (Row nX nA) : ℝ) *
        expAt M k (fun p => ∑ r : Row nX nA, (zeroMass M (muAt M p) r) ^ 2) := by
    have hwcs := weighted_cauchy_schwarz_finset (Finset.univ : Finset (Path nX nA k))
      (pathProb M) (fun p => ∑ r : Row nX nA, zeroMass M (muAt M p) r)
      (fun p _ => pathProb_nonneg M p)
    rw [pathProb_sum M k, one_mul] at hwcs
    have hpt : ∀ p : Path nX nA k, 0 < pathProb M p →
        (∑ r : Row nX nA, zeroMass M (muAt M p) r) ^ 2 ≤
          (Fintype.card (Row nX nA) : ℝ) * ∑ r : Row nX nA, (zeroMass M (muAt M p) r) ^ 2 := fun p _ => by
      simpa [Finset.card_univ] using sum_sq_le_card_mul_sum_sq Finset.univ (fun r => zeroMass M (muAt M p) r)
    have hmono := expAt_mono M k hpt
    rw [expAt_const_mul] at hmono
    exact le_trans hwcs hmono
  have hle_rhs : (expAt M k (fun p => ∑ r : Row nX nA, zeroMass M (muAt M p) r)) ^ 2 ≤
      (Real.sqrt ((Fintype.card (Row nX nA) : ℝ) * C) * (k : ℝ) ^ (-(1 - M.b))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_pos hNpos hC).le]
    have hrpow : ((k : ℝ) ^ (-(1 - M.b))) ^ 2 = (k : ℝ) ^ (-(2 * (1 - M.b))) := by
      rw [← Real.rpow_natCast ((k : ℝ) ^ (-(1 - M.b))) 2, ← Real.rpow_mul hkpos.le]
      congr 1; push_cast; ring
    rw [hrpow, mul_assoc]
    exact le_trans hsq_exp (mul_le_mul_of_nonneg_left (hK k (le_trans (le_max_right _ _) hk)) hNpos.le)
  have h0 : 0 ≤ expAt M k (fun p => ∑ r : Row nX nA, zeroMass M (muAt M p) r) :=
    expAt_nonneg M k (fun p _ => Finset.sum_nonneg (fun r _ =>
      zeroMass_nonneg M (fun r' y => softmax_nonneg M.hnX (phiAt M p r') y) r))
  have hr0 : 0 ≤ Real.sqrt ((Fintype.card (Row nX nA) : ℝ) * C) * (k : ℝ) ^ (-(1 - M.b)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hkpos.le _)
  dsimp only
  rw [← Real.sqrt_sq h0, ← Real.sqrt_sq hr0]
  exact Real.sqrt_le_sqrt hle_rhs

lemma zeroErr_isBigO (M : TabularInstance nX nA) :
    IsBigO (zeroErr M) (fun k => (k : ℝ) ^ (-(2 * (1 - M.b)))) := by
  rcases zero_entry_upper_bound_sq M with ⟨C, hC, K, hK⟩
  refine ⟨C, hC, K, fun k hk => ?_⟩
  have hpt : ∀ p : Path nX nA k, 0 < pathProb M p →
      (∑ r : Row nX nA, ∑ z : Fin nX, if muStar M r z = 0 then (muAt M p r z) ^ 2 else 0) ≤
        ∑ r : Row nX nA, (zeroMass M (muAt M p) r) ^ 2 := by
    intro p _
    refine Finset.sum_le_sum (fun r _ => ?_)
    have hrew : (∑ z : Fin nX, if muStar M r z = 0 then (muAt M p r z) ^ 2 else 0) =
        ∑ z ∈ zeroSet M r, (muAt M p r z) ^ 2 := by
      unfold zeroSet; classical rw [Finset.sum_filter]
    rw [hrew]
    have hterm : ∀ z ∈ zeroSet M r, (muAt M p r z) ^ 2 ≤ muAt M p r z * zeroMass M (muAt M p) r := by
      intro z hz
      have h0 : 0 ≤ muAt M p r z := softmax_nonneg M.hnX (phiAt M p r) z
      have hle : muAt M p r z ≤ zeroMass M (muAt M p) r :=
        Finset.single_le_sum (fun w _ => softmax_nonneg M.hnX (phiAt M p r) w) hz
      nlinarith only [h0, hle]
    calc ∑ z ∈ zeroSet M r, (muAt M p r z) ^ 2
        ≤ ∑ z ∈ zeroSet M r, muAt M p r z * zeroMass M (muAt M p) r := Finset.sum_le_sum hterm
      _ = (zeroMass M (muAt M p) r) ^ 2 := by rw [← Finset.sum_mul]; unfold zeroMass; ring
  exact le_trans (expAt_mono M k hpt) (hK k hk)

lemma zeroMass_eq_zero_of_not_Z (M : TabularInstance nX nA) (hnoZ : ¬ HasZeroTarget M)
    (μ : DistMat nX nA) (r : Row nX nA) : zeroMass M μ r = 0 := by
  unfold zeroMass
  refine Finset.sum_eq_zero (fun z hz => ?_)
  rw [mem_zeroSet_iff] at hz
  exact absurd ⟨r, z, hz⟩ hnoZ

-- ============================================================================
-- Section 7: Positive-Support KL & Universal Upper Bound on R_k (Prop 4)
-- ============================================================================

def posSoftmax (M : TabularInstance nX nA) (r : Row nX nA) (v : Fin nX → ℝ) (y : Fin nX) : ℝ :=
  if y ∈ suppSet M r then Real.exp (v y) / ∑ z ∈ suppSet M r, Real.exp (v z) else 0

lemma posSoftmax_denom_pos (M : TabularInstance nX nA) (r : Row nX nA) (v : Fin nX → ℝ) :
    0 < ∑ z ∈ suppSet M r, Real.exp (v z) := by
  rcases suppSet_nonempty M r with ⟨y₀, hy₀⟩
  exact lt_of_lt_of_le (Real.exp_pos (v y₀))
    (Finset.single_le_sum (fun z _ => (Real.exp_pos (v z)).le) hy₀)

lemma posSoftmax_pos_of_mem (M : TabularInstance nX nA) (r : Row nX nA) (v : Fin nX → ℝ)
    {y : Fin nX} (hy : y ∈ suppSet M r) : 0 < posSoftmax M r v y := by
  unfold posSoftmax
  rw [if_pos hy]
  exact div_pos (Real.exp_pos _) (posSoftmax_denom_pos M r v)

lemma posSoftmax_nonneg (M : TabularInstance nX nA) (r : Row nX nA) (v : Fin nX → ℝ)
    (y : Fin nX) : 0 ≤ posSoftmax M r v y := by
  unfold posSoftmax
  split_ifs
  · exact div_nonneg (Real.exp_pos _).le (posSoftmax_denom_pos M r v).le
  · exact le_rfl

lemma posSoftmax_eq_zero_of_not_mem (M : TabularInstance nX nA) (r : Row nX nA) (v : Fin nX → ℝ)
    {y : Fin nX} (hy : y ∉ suppSet M r) : posSoftmax M r v y = 0 := by
  unfold posSoftmax
  exact if_neg hy

lemma posSoftmax_sum_supp (M : TabularInstance nX nA) (r : Row nX nA) (v : Fin nX → ℝ) :
    ∑ y ∈ suppSet M r, posSoftmax M r v y = 1 := by
  have hcongr : ∑ y ∈ suppSet M r, posSoftmax M r v y =
      ∑ y ∈ suppSet M r, Real.exp (v y) * (∑ z ∈ suppSet M r, Real.exp (v z))⁻¹ :=
    Finset.sum_congr rfl (fun y hy => by unfold posSoftmax; rw [if_pos hy, div_eq_mul_inv])
  rw [hcongr, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (posSoftmax_denom_pos M r v).ne'

lemma posSoftmax_sum (M : TabularInstance nX nA) (r : Row nX nA) (v : Fin nX → ℝ) :
    ∑ y : Fin nX, posSoftmax M r v y = 1 := by
  rw [← sum_suppSet_add_zeroSet M r, posSoftmax_sum_supp M r v]
  have h0 : ∑ z ∈ zeroSet M r, posSoftmax M r v z = 0 := by
    refine Finset.sum_eq_zero (fun z hz => posSoftmax_eq_zero_of_not_mem M r v ?_)
    intro hmem
    exact Finset.disjoint_left.mp (suppSet_disjoint_zeroSet M r) hmem hz
  linarith

lemma posSoftmax_le_one (M : TabularInstance nX nA) (r : Row nX nA) (v : Fin nX → ℝ)
    (y : Fin nX) : posSoftmax M r v y ≤ 1 := by
  rw [← posSoftmax_sum M r v]
  exact Finset.single_le_sum (fun z _ => posSoftmax_nonneg M r v z) (Finset.mem_univ y)

lemma softmax_eq_one_sub_zeroMass_mul_posSoftmax (M : TabularInstance nX nA)
    (φ : Logits nX nA) (r : Row nX nA) {y : Fin nX} (hy : y ∈ suppSet M r) :
    softmax (φ r) y = (1 - zeroMass M (softmaxRowwise φ) r) * posSoftmax M r (φ r) y := by
  have h1sub : 1 - zeroMass M (softmaxRowwise φ) r =
      (∑ z ∈ suppSet M r, Real.exp (φ r z)) / (∑ z : Fin nX, Real.exp (φ r z)) := by
    have hsum := sum_suppSet_add_zeroSet M r (fun z => softmax (φ r) z)
    rw [softmax_sum M.hnX (φ r)] at hsum
    have hsupp : ∑ z ∈ suppSet M r, softmax (φ r) z =
        (∑ z ∈ suppSet M r, Real.exp (φ r z)) / (∑ z : Fin nX, Real.exp (φ r z)) := by
      unfold softmax; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
    unfold zeroMass softmaxRowwise
    linarith
  rw [h1sub]
  unfold softmax posSoftmax
  rw [if_pos hy]
  have hden : ∑ z ∈ suppSet M r, Real.exp (φ r z) ≠ 0 := (posSoftmax_denom_pos M r (φ r)).ne'
  field_simp [hden]

lemma softmax_le_posSoftmax_of_mem (M : TabularInstance nX nA)
    (φ : Logits nX nA) (r : Row nX nA) {y : Fin nX} (hy : y ∈ suppSet M r) :
    softmax (φ r) y ≤ posSoftmax M r (φ r) y := by
  rw [softmax_eq_one_sub_zeroMass_mul_posSoftmax M φ r hy]
  have hzm : 0 ≤ zeroMass M (softmaxRowwise φ) r :=
    zeroMass_nonneg M (μ := softmaxRowwise φ) (fun r' z => softmax_nonneg M.hnX (φ r') z) r
  have hp : 0 ≤ posSoftmax M r (φ r) y := posSoftmax_nonneg M r (φ r) y
  nlinarith

lemma rowL2Sq_le_rowL1_sq {m : ℕ} (u v : Fin m → ℝ) :
    rowL2Sq u v ≤ (rowL1 u v) ^ 2 := by
  unfold rowL2Sq rowL1
  have hterm : ∀ y : Fin m, (u y - v y) ^ 2 ≤ |u y - v y| * ∑ z : Fin m, |u z - v z| := by
    intro y
    rw [← sq_abs (u y - v y), sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun z => |u z - v z|) (fun z _ => abs_nonneg _) (Finset.mem_univ y))
      (abs_nonneg _)
  calc ∑ y : Fin m, (u y - v y) ^ 2
      ≤ ∑ y : Fin m, |u y - v y| * ∑ z : Fin m, |u z - v z| := Finset.sum_le_sum (fun y _ => hterm y)
    _ = (∑ y : Fin m, |u y - v y|) ^ 2 := by rw [← Finset.sum_mul, sq]

lemma rowL1_softmax_posSoftmax (M : TabularInstance nX nA) (φ : Logits nX nA) (r : Row nX nA) :
    rowL1 (softmax (φ r)) (posSoftmax M r (φ r)) = 2 * zeroMass M (softmaxRowwise φ) r := by
  unfold rowL1
  rw [← sum_suppSet_add_zeroSet M r]
  have hsupp : ∑ y ∈ suppSet M r, |softmax (φ r) y - posSoftmax M r (φ r) y| =
      zeroMass M (softmaxRowwise φ) r := by
    have hterm : ∀ y ∈ suppSet M r, |softmax (φ r) y - posSoftmax M r (φ r) y| =
        zeroMass M (softmaxRowwise φ) r * posSoftmax M r (φ r) y := by
      intro y hy
      have hle := softmax_le_posSoftmax_of_mem M φ r hy
      rw [abs_of_nonpos (sub_nonpos.mpr hle), softmax_eq_one_sub_zeroMass_mul_posSoftmax M φ r hy]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, posSoftmax_sum_supp M r (φ r), mul_one]
  have hzero : ∑ z ∈ zeroSet M r, |softmax (φ r) z - posSoftmax M r (φ r) z| =
      zeroMass M (softmaxRowwise φ) r := by
    unfold zeroMass softmaxRowwise
    refine Finset.sum_congr rfl (fun z hz => ?_)
    have hnot : z ∉ suppSet M r := fun hm =>
      Finset.disjoint_left.mp (suppSet_disjoint_zeroSet M r) hm hz
    rw [posSoftmax_eq_zero_of_not_mem M r (φ r) hnot, sub_zero,
      abs_of_nonneg (softmax_nonneg M.hnX (φ r) z)]
  linarith

lemma rowL2Sq_softmax_posSoftmax_le (M : TabularInstance nX nA) (φ : Logits nX nA) (r : Row nX nA) :
    rowL2Sq (softmax (φ r)) (posSoftmax M r (φ r)) ≤ 4 * (zeroMass M (softmaxRowwise φ) r) ^ 2 := by
  calc rowL2Sq (softmax (φ r)) (posSoftmax M r (φ r))
      ≤ (rowL1 (softmax (φ r)) (posSoftmax M r (φ r))) ^ 2 := rowL2Sq_le_rowL1_sq _ _
    _ = (2 * zeroMass M (softmaxRowwise φ) r) ^ 2 := by rw [rowL1_softmax_posSoftmax]
    _ = 4 * (zeroMass M (softmaxRowwise φ) r) ^ 2 := by ring

lemma rowL2Sq_softmax_muStar_le (M : TabularInstance nX nA) (φ : Logits nX nA) (r : Row nX nA) :
    rowL2Sq (softmax (φ r)) (muStar M r) ≤
      2 * rowL2Sq (posSoftmax M r (φ r)) (muStar M r) + 8 * (zeroMass M (softmaxRowwise φ) r) ^ 2 := by
  have htri : rowL2Sq (softmax (φ r)) (muStar M r) ≤
      2 * rowL2Sq (posSoftmax M r (φ r)) (muStar M r) +
        2 * rowL2Sq (softmax (φ r)) (posSoftmax M r (φ r)) := by
    unfold rowL2Sq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun y _ => ?_)
    have hsq : 0 ≤ ((posSoftmax M r (φ r) y - muStar M r y) -
        (softmax (φ r) y - posSoftmax M r (φ r) y)) ^ 2 := sq_nonneg _
    linarith
  linarith [rowL2Sq_softmax_posSoftmax_le M φ r]

def posKLRow (M : TabularInstance nX nA) (r : Row nX nA) (v : Fin nX → ℝ) : ℝ :=
  ∑ y ∈ suppSet M r, muStar M r y * Real.log (muStar M r y / posSoftmax M r v y)

def LPos (M : TabularInstance nX nA) (φ : Logits nX nA) : ℝ :=
  ∑ r : Row nX nA, rowWeight M r * posKLRow M r (φ r)

lemma pinsker_posKLRow (M : TabularInstance nX nA) (r : Row nX nA) (v : Fin nX → ℝ) :
    (rowL1 (muStar M r) (posSoftmax M r v)) ^ 2 ≤ 2 * posKLRow M r v := by
  have hl1 : rowL1 (muStar M r) (posSoftmax M r v) =
      ∑ y ∈ suppSet M r, |muStar M r y - posSoftmax M r v y| := by
    unfold rowL1
    rw [← sum_suppSet_add_zeroSet M r]
    have h0 : ∑ z ∈ zeroSet M r, |muStar M r z - posSoftmax M r v z| = 0 := by
      refine Finset.sum_eq_zero (fun z hz => ?_)
      have hmz : muStar M r z = 0 := (mem_zeroSet_iff M r z).mp hz
      have hnot : z ∉ suppSet M r := fun hm =>
        Finset.disjoint_left.mp (suppSet_disjoint_zeroSet M r) hm hz
      rw [hmz, posSoftmax_eq_zero_of_not_mem M r v hnot]; simp
    linarith
  have hkl : posKLRow M r v =
      ∑ y ∈ suppSet M r, if 0 < muStar M r y then
        muStar M r y * Real.log (muStar M r y / posSoftmax M r v y) else 0 := by
    unfold posKLRow
    refine Finset.sum_congr rfl (fun y hy => ?_)
    rw [if_pos ((mem_suppSet_iff M r y).mp hy)]
  rw [hl1, hkl]
  exact pinsker_finset (suppSet M r) (muStar M r) (posSoftmax M r v)
    (fun y _ => muStar_nonneg M r y) (sum_suppSet_muStar M r)
    (fun y hy => posSoftmax_pos_of_mem M r v hy) (posSoftmax_sum_supp M r v)

lemma posKLRow_nonneg (M : TabularInstance nX nA) (r : Row nX nA) (v : Fin nX → ℝ) :
    0 ≤ posKLRow M r v := by
  have h := pinsker_posKLRow M r v
  nlinarith [sq_nonneg (rowL1 (muStar M r) (posSoftmax M r v))]

lemma LPos_nonneg (M : TabularInstance nX nA) (φ : Logits nX nA) :
    0 ≤ LPos M φ :=
  Finset.sum_nonneg (fun r _ => mul_nonneg (rowWeight_pos M r).le (posKLRow_nonneg M r (φ r)))

lemma posKLRow_smooth (M : TabularInstance nX nA) (r : Row nX nA) (v Δ : Fin nX → ℝ) :
    posKLRow M r (fun y => v y + Δ y) - posKLRow M r v ≤
      (∑ y : Fin nX, (posSoftmax M r v y - muStar M r y) * Δ y) + (1 / 2) * ∑ y : Fin nX, (Δ y) ^ 2 := by
  set Z0 := ∑ z ∈ suppSet M r, Real.exp (v z)
  set Z1 := ∑ z ∈ suppSet M r, Real.exp (v z + Δ z)
  have hZ0 : 0 < Z0 := posSoftmax_denom_pos M r v
  have hZ1 : 0 < Z1 := posSoftmax_denom_pos M r (fun z => v z + Δ z)
  have hratio : Z1 / Z0 = ∑ y ∈ suppSet M r, posSoftmax M r v y * Real.exp (Δ y) := by
    dsimp only [Z1, Z0]
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    unfold posSoftmax
    rw [if_pos hy, Real.exp_add]
    ring
  have hdiff : posKLRow M r (fun y => v y + Δ y) - posKLRow M r v =
      -(∑ y ∈ suppSet M r, muStar M r y * Δ y) + Real.log (Z1 / Z0) := by
    unfold posKLRow
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ y ∈ suppSet M r,
        muStar M r y * Real.log (muStar M r y / posSoftmax M r (fun z => v z + Δ z) y) -
          muStar M r y * Real.log (muStar M r y / posSoftmax M r v y) =
          muStar M r y * (-Δ y + Real.log (Z1 / Z0)) := by
      intro y hy
      have hmy : 0 < muStar M r y := (mem_suppSet_iff M r y).mp hy
      have hs0 : 0 < posSoftmax M r v y := posSoftmax_pos_of_mem M r v hy
      have hs1 : 0 < posSoftmax M r (fun z => v z + Δ z) y := posSoftmax_pos_of_mem M r _ hy
      rw [← mul_sub]
      congr 1
      rw [Real.log_div hmy.ne' hs1.ne', Real.log_div hmy.ne' hs0.ne']
      unfold posSoftmax
      rw [if_pos hy, if_pos hy, Real.log_div (Real.exp_pos _).ne' hZ1.ne',
        Real.log_div (Real.exp_pos _).ne' hZ0.ne',
        Real.log_exp, Real.log_exp, Real.log_div hZ1.ne' hZ0.ne']
      ring
    rw [Finset.sum_congr rfl hterm]
    simp_rw [mul_add, mul_neg]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, sum_suppSet_muStar M r,
      one_mul]
  have hsm := logSumExp_smooth (suppSet M r) (posSoftmax M r v) Δ
    (fun y _ => posSoftmax_nonneg M r v y) (posSoftmax_sum_supp M r v)
  have hlin_supp : ∑ y ∈ suppSet M r, (posSoftmax M r v y - muStar M r y) * Δ y =
      ∑ y : Fin nX, (posSoftmax M r v y - muStar M r y) * Δ y := by
    rw [← sum_suppSet_add_zeroSet M r]
    have h0 : ∑ z ∈ zeroSet M r, (posSoftmax M r v z - muStar M r z) * Δ z = 0 := by
      refine Finset.sum_eq_zero (fun z hz => ?_)
      have hmz : muStar M r z = 0 := (mem_zeroSet_iff M r z).mp hz
      have hnot : z ∉ suppSet M r := fun hm =>
        Finset.disjoint_left.mp (suppSet_disjoint_zeroSet M r) hm hz
      rw [posSoftmax_eq_zero_of_not_mem M r v hnot, hmz]; ring
    linarith
  have hsq_le : ∑ y ∈ suppSet M r, (Δ y) ^ 2 ≤ ∑ y : Fin nX, (Δ y) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => sq_nonneg _)
  have hlin_split : ∑ y ∈ suppSet M r, (posSoftmax M r v y - muStar M r y) * Δ y =
      (∑ y ∈ suppSet M r, posSoftmax M r v y * Δ y) - ∑ y ∈ suppSet M r, muStar M r y * Δ y := by
    simp_rw [sub_mul]; rw [Finset.sum_sub_distrib]
  rw [hdiff, hratio, ← hlin_supp, hlin_split]
  linarith

lemma posKLRow_le_quad_on_loc (M : TabularInstance nX nA) (φ : Logits nX nA) (r : Row nX nA)
    (hloc : rowL1 (softmax (φ r)) (muStar M r) ≤ pMin M / 2) :
    posKLRow M r (φ r) ≤ (2 / pMin M) * rowL2Sq (posSoftmax M r (φ r)) (muStar M r) := by
  have hpmin : 0 < pMin M := pMin_pos M
  have hrew : posKLRow M r (φ r) =
      ∑ y ∈ suppSet M r, (muStar M r y * Real.log (muStar M r y / posSoftmax M r (φ r) y) +
        posSoftmax M r (φ r) y - muStar M r y) := by
    unfold posKLRow
    simp_rw [add_sub_assoc]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      posSoftmax_sum_supp M r (φ r), sum_suppSet_muStar M r]
    ring
  rw [hrew]
  have hterm : ∀ y ∈ suppSet M r,
      muStar M r y * Real.log (muStar M r y / posSoftmax M r (φ r) y) +
        posSoftmax M r (φ r) y - muStar M r y ≤
      (2 / pMin M) * (posSoftmax M r (φ r) y - muStar M r y) ^ 2 := by
    intro y hy
    have hmy : 0 < muStar M r y := (mem_suppSet_iff M r y).mp hy
    have hps_pos : 0 < posSoftmax M r (φ r) y := posSoftmax_pos_of_mem M r (φ r) hy
    have hdiff : |softmax (φ r) y - muStar M r y| ≤ pMin M / 2 := by
      calc |softmax (φ r) y - muStar M r y|
          ≤ rowL1 (softmax (φ r)) (muStar M r) := by
            unfold rowL1
            exact Finset.single_le_sum (f := fun z => |softmax (φ r) z - muStar M r z|)
              (fun z _ => abs_nonneg _) (Finset.mem_univ y)
        _ ≤ pMin M / 2 := hloc
    have hsm_ge : pMin M / 2 ≤ softmax (φ r) y := by
      have hpm := pMin_le M hmy
      have habs := (abs_le.mp hdiff).1
      linarith
    have hps_ge : pMin M / 2 ≤ posSoftmax M r (φ r) y :=
      le_trans hsm_ge (softmax_le_posSoftmax_of_mem M φ r hy)
    have h1 := mul_log_div_add_sub_le hmy hps_pos
    have h2 : (muStar M r y - posSoftmax M r (φ r) y) ^ 2 / posSoftmax M r (φ r) y ≤
        (muStar M r y - posSoftmax M r (φ r) y) ^ 2 / (pMin M / 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hps_ge
    have halg : (muStar M r y - posSoftmax M r (φ r) y) ^ 2 / (pMin M / 2) =
        (2 / pMin M) * (posSoftmax M r (φ r) y - muStar M r y) ^ 2 := by
      field_simp [hpmin.ne']; ring
    linarith
  calc ∑ y ∈ suppSet M r, (muStar M r y * Real.log (muStar M r y / posSoftmax M r (φ r) y) +
          posSoftmax M r (φ r) y - muStar M r y)
      ≤ ∑ y ∈ suppSet M r, (2 / pMin M) * (posSoftmax M r (φ r) y - muStar M r y) ^ 2 :=
        Finset.sum_le_sum hterm
    _ = (2 / pMin M) * ∑ y ∈ suppSet M r, (posSoftmax M r (φ r) y - muStar M r y) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ (2 / pMin M) * rowL2Sq (posSoftmax M r (φ r)) (muStar M r) := by
        unfold rowL2Sq
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => sq_nonneg _))
          (by positivity)

lemma LPos_le_bound_on_loc (M : TabularInstance nX nA) (φ : Logits nX nA)
    (hloc : ∀ r : Row nX nA, rowL1 (softmax (φ r)) (muStar M r) ≤ pMin M / 2) :
    LPos M φ ≤ (4 / pMin M) * totalWeight M := by
  have hpmin : 0 < pMin M := pMin_pos M
  unfold LPos totalWeight
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun r _ => ?_)
  have h1 := posKLRow_le_quad_on_loc M φ r (hloc r)
  have h2 : rowL2Sq (posSoftmax M r (φ r)) (muStar M r) ≤ 2 :=
    prob_diff_sq_sum_le_two (posSoftmax_nonneg M r (φ r)) (posSoftmax_sum M r (φ r))
      (muStar_nonneg M r) (muStar_sum M r)
  have hkl_le : posKLRow M r (φ r) ≤ 4 / pMin M := by
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / pMin M)
    have h4 : 2 / pMin M * 2 = 4 / pMin M := by ring
    linarith
  have hw := (rowWeight_pos M r).le
  nlinarith

lemma LPos_condExp_first_order (M : TabularInstance nX nA) (j : ℕ) (φ : Logits nX nA) :
    ∑ r : Row nX nA, rowWeight M r *
      (∑ y : Fin nX, (posSoftmax M r (φ r) y - muStar M r y) *
        condExp M φ (fun ω => stepUpdate M j φ ω r y - φ r y)) ≤
      stepSize M j * (
        -((1 - (qGamma M) ^ 3) / 2) *
          (∑ r : Row nX nA, rowWeight M r * rowL2Sq (posSoftmax M r (φ r)) (muStar M r)) +
        ((4 * (M.γ ^ 2 * (Real.sqrt M.γ)⁻¹ + 1)) / (1 - (qGamma M) ^ 3)) *
          (∑ r : Row nX nA, rowWeight M r * (zeroMass M (softmaxRowwise φ) r) ^ 2)) := by
  set Δ : Row nX nA → Fin nX → ℝ := fun r y => posSoftmax M r (φ r) y - muStar M r y
  set ζ : Row nX nA → Fin nX → ℝ := fun r y => softmax (φ r) y - posSoftmax M r (φ r) y
  set F : Row nX nA → Fin nX → ℝ := fun r y =>
    M.γ * (∑ r' : Row nX nA, Q M r r' * ζ r' y) - ζ r y
  set η := 1 - (qGamma M) ^ 3
  have hη : 0 < η := one_sub_qGamma_cube_pos M
  have hbell : ∀ r y, bellmanOp M (softmaxRowwise φ) r y - softmax (φ r) y =
      (M.γ * (∑ r' : Row nX nA, Q M r r' * Δ r' y) - Δ r y) + F r y := by
    intro r y
    have hstar := congrFun (congrFun (muStar_bellman M) r) y
    unfold bellmanOp at hstar ⊢
    have hsplit : ∑ r' : Row nX nA, Q M r r' * (softmaxRowwise φ r' y - muStar M r' y) =
        (∑ r' : Row nX nA, Q M r r' * Δ r' y) + (∑ r' : Row nX nA, Q M r r' * ζ r' y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r' _ => ?_)
      dsimp only [Δ, ζ, softmaxRowwise]; ring
    have hdiff : ∑ r' : Row nX nA, Q M r r' * softmaxRowwise φ r' y -
        ∑ r' : Row nX nA, Q M r r' * muStar M r' y =
        ∑ r' : Row nX nA, Q M r r' * (softmaxRowwise φ r' y - muStar M r' y) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun r' _ => by ring)
    dsimp only [Δ, ζ, F, softmaxRowwise] at hsplit hdiff ⊢
    have hγmul : M.γ * (∑ r' : Row nX nA, Q M r r' * softmax (φ r') y -
        ∑ r' : Row nX nA, Q M r r' * muStar M r' y) =
        M.γ * (∑ r' : Row nX nA, Q M r r' * (posSoftmax M r' (φ r') y - muStar M r' y)) +
        M.γ * (∑ r' : Row nX nA, Q M r r' * (softmax (φ r') y - posSoftmax M r' (φ r') y)) := by
      rw [hdiff, hsplit, mul_add]
    linarith
  have hrew : ∑ r : Row nX nA, rowWeight M r *
      (∑ y : Fin nX, Δ r y * condExp M φ (fun ω => stepUpdate M j φ ω r y - φ r y)) =
      stepSize M j * (
        (M.γ * (∑ r, ∑ r', rowWeight M r * Q M r r' * (∑ y, Δ r y * Δ r' y)) -
          ∑ r, rowWeight M r * rowL2Sq (posSoftmax M r (φ r)) (muStar M r)) +
        ∑ r, rowWeight M r * (∑ y, Δ r y * F r y)) := by
    simp_rw [condExp_stepUpdate_sub, hbell]
    have hstep1 : ∀ r : Row nX nA,
        rowWeight M r * (∑ y : Fin nX, Δ r y * (stepSize M j *
          ((M.γ * (∑ r', Q M r r' * Δ r' y) - Δ r y) + F r y))) =
        stepSize M j * (
          M.γ * (∑ r', rowWeight M r * Q M r r' * (∑ y, Δ r y * Δ r' y)) -
          rowWeight M r * rowL2Sq (posSoftmax M r (φ r)) (muStar M r) +
          rowWeight M r * (∑ y, Δ r y * F r y)) := by
      intro r
      have hterm : ∀ y : Fin nX,
          Δ r y * (stepSize M j * ((M.γ * (∑ r', Q M r r' * Δ r' y) - Δ r y) + F r y)) =
          stepSize M j * (M.γ * (∑ r', Q M r r' * (Δ r y * Δ r' y)) - (Δ r y) ^ 2 + Δ r y * F r y) := by
        intro y
        have hmul : Δ r y * ∑ r', Q M r r' * Δ r' y = ∑ r', Q M r r' * (Δ r y * Δ r' y) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r' _ => by ring)
        rw [← hmul]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hpull : ∑ r' : Row nX nA, ∑ y : Fin nX, Q M r r' * (Δ r y * Δ r' y) =
          ∑ r' : Row nX nA, Q M r r' * ∑ y : Fin nX, Δ r y * Δ r' y :=
        Finset.sum_congr rfl (fun r' _ => (Finset.mul_sum _ _ _).symm)
      rw [hpull]
      have hpull2 : rowWeight M r * (∑ r' : Row nX nA, Q M r r' * ∑ y : Fin nX, Δ r y * Δ r' y) =
          ∑ r' : Row nX nA, rowWeight M r * Q M r r' * ∑ y : Fin nX, Δ r y * Δ r' y := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r' _ => by ring)
      unfold rowL2Sq
      dsimp only [Δ]
      calc rowWeight M r * (stepSize M j *
              (M.γ * (∑ r', Q M r r' * ∑ y, (posSoftmax M r (φ r) y - muStar M r y) *
                (posSoftmax M r' (φ r') y - muStar M r' y)) -
              ∑ y, (posSoftmax M r (φ r) y - muStar M r y) ^ 2 +
              ∑ y, (posSoftmax M r (φ r) y - muStar M r y) * F r y))
          = stepSize M j * (M.γ * (rowWeight M r * ∑ r', Q M r r' *
                ∑ y, (posSoftmax M r (φ r) y - muStar M r y) *
                  (posSoftmax M r' (φ r') y - muStar M r' y)) -
              rowWeight M r * ∑ y, (posSoftmax M r (φ r) y - muStar M r y) ^ 2 +
              rowWeight M r * ∑ y, (posSoftmax M r (φ r) y - muStar M r y) * F r y) := by ring
        _ = _ := by rw [hpull2]
    simp_rw [hstep1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ (stepSize_nonneg M j)
  -- Part 1: weighted Cauchy-Schwarz contraction on Δ
  have hΔ_bound : M.γ * (∑ r, ∑ r', rowWeight M r * Q M r r' * (∑ y, Δ r y * Δ r' y)) -
      ∑ r, rowWeight M r * rowL2Sq (posSoftmax M r (φ r)) (muStar M r) ≤
      -η * (∑ r, rowWeight M r * rowL2Sq (posSoftmax M r (φ r)) (muStar M r)) := by
    have hcs := weighted_cs_contraction M Finset.univ (rowWeight M)
      (fun r => (rowWeight_pos M r).le) (rowWeight_Q_le M) Δ
    have hmul := mul_le_mul_of_nonneg_left hcs M.hγ_pos.le
    have hγq : M.γ * (qGamma M)⁻¹ = (qGamma M) ^ 3 := by
      rw [← qGamma_pow_four M]
      have hqp : qGamma M ≠ 0 := (qGamma_pos M).ne'
      field_simp [hqp]
    have hsum_eq : ∑ r : Row nX nA, rowWeight M r * ∑ y : Fin nX, (Δ r y) ^ 2 =
        ∑ r : Row nX nA, rowWeight M r * rowL2Sq (posSoftmax M r (φ r)) (muStar M r) := rfl
    rw [hsum_eq, ← mul_assoc, hγq] at hmul
    dsimp only [η]; linarith
  -- Part 2: Young's inequality on Δ · F
  have hF_sq : ∑ r : Row nX nA, rowWeight M r * (∑ y : Fin nX, (F r y) ^ 2) ≤
      8 * (M.γ ^ 2 * (Real.sqrt M.γ)⁻¹ + 1) *
        (∑ r : Row nX nA, rowWeight M r * (zeroMass M (softmaxRowwise φ) r) ^ 2) := by
    have hpt : ∀ r y, (F r y) ^ 2 ≤
        2 * M.γ ^ 2 * (∑ r' : Row nX nA, Q M r r' * (ζ r' y) ^ 2) + 2 * (ζ r y) ^ 2 := by
      intro r y
      have h1 : (F r y) ^ 2 ≤ 2 * (M.γ * ∑ r', Q M r r' * ζ r' y) ^ 2 + 2 * (ζ r y) ^ 2 := by
        dsimp only [F]; nlinarith [sq_nonneg (M.γ * ∑ r', Q M r r' * ζ r' y + ζ r y)]
      have hcs := weighted_cauchy_schwarz_finset Finset.univ (Q M r) (fun r' => ζ r' y)
        (fun r' _ => Q_nonneg M r r')
      rw [Q_sum M r, one_mul] at hcs
      rw [mul_pow] at h1
      nlinarith [sq_nonneg M.γ]
    have hrow : ∀ r : Row nX nA, ∑ y : Fin nX, (F r y) ^ 2 ≤
        2 * M.γ ^ 2 * (∑ r' : Row nX nA, Q M r r' * rowL2Sq (softmax (φ r')) (posSoftmax M r' (φ r'))) +
          2 * rowL2Sq (softmax (φ r)) (posSoftmax M r (φ r)) := by
      intro r
      calc ∑ y : Fin nX, (F r y) ^ 2
          ≤ ∑ y : Fin nX, (2 * M.γ ^ 2 * (∑ r', Q M r r' * (ζ r' y) ^ 2) + 2 * (ζ r y) ^ 2) :=
            Finset.sum_le_sum (fun y _ => hpt r y)
        _ = 2 * M.γ ^ 2 * (∑ y, ∑ r', Q M r r' * (ζ r' y) ^ 2) + 2 * ∑ y, (ζ r y) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 2 * M.γ ^ 2 * (∑ r', Q M r r' * rowL2Sq (softmax (φ r')) (posSoftmax M r' (φ r'))) +
              2 * rowL2Sq (softmax (φ r)) (posSoftmax M r (φ r)) := by
            rw [Finset.sum_comm]
            congr 2
            refine Finset.sum_congr rfl (fun r' _ => ?_)
            rw [← Finset.mul_sum]; rfl
    calc ∑ r : Row nX nA, rowWeight M r * (∑ y : Fin nX, (F r y) ^ 2)
        ≤ ∑ r : Row nX nA, rowWeight M r *
            (2 * M.γ ^ 2 * (∑ r', Q M r r' * rowL2Sq (softmax (φ r')) (posSoftmax M r' (φ r'))) +
              2 * rowL2Sq (softmax (φ r)) (posSoftmax M r (φ r))) :=
          Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hrow r) (rowWeight_pos M r).le)
      _ = 2 * M.γ ^ 2 * (∑ r', (∑ r, rowWeight M r * Q M r r') *
              rowL2Sq (softmax (φ r')) (posSoftmax M r' (φ r'))) +
            2 * ∑ r, rowWeight M r * rowL2Sq (softmax (φ r)) (posSoftmax M r (φ r)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · have h1 : ∀ r, rowWeight M r *
                (2 * M.γ ^ 2 * ∑ r', Q M r r' * rowL2Sq (softmax (φ r')) (posSoftmax M r' (φ r'))) =
                2 * M.γ ^ 2 * ∑ r', rowWeight M r * Q M r r' *
                  rowL2Sq (softmax (φ r')) (posSoftmax M r' (φ r')) := fun r => by
              have hpull : rowWeight M r * ∑ r', Q M r r' * rowL2Sq (softmax (φ r')) (posSoftmax M r' (φ r')) =
                  ∑ r', rowWeight M r * Q M r r' * rowL2Sq (softmax (φ r')) (posSoftmax M r' (φ r')) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r' _ => by ring)
              rw [← hpull]; ring
            simp_rw [h1]
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun r' _ => by rw [← Finset.sum_mul])
          · symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by ring)
      _ ≤ 2 * M.γ ^ 2 * (∑ r', ((Real.sqrt M.γ)⁻¹ * rowWeight M r') *
              rowL2Sq (softmax (φ r')) (posSoftmax M r' (φ r'))) +
            2 * ∑ r, rowWeight M r * rowL2Sq (softmax (φ r)) (posSoftmax M r (φ r)) := by
          have hq : ∑ r', (∑ r, rowWeight M r * Q M r r') *
              rowL2Sq (softmax (φ r')) (posSoftmax M r' (φ r')) ≤
              ∑ r', ((Real.sqrt M.γ)⁻¹ * rowWeight M r') *
                rowL2Sq (softmax (φ r')) (posSoftmax M r' (φ r')) :=
            Finset.sum_le_sum (fun r' _ => mul_le_mul_of_nonneg_right (rowWeight_Q_le M r')
              (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
          linarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * M.γ ^ 2)]
      _ = 2 * (M.γ ^ 2 * (Real.sqrt M.γ)⁻¹ + 1) *
            ∑ r, rowWeight M r * rowL2Sq (softmax (φ r)) (posSoftmax M r (φ r)) := by
          have hpull : ∑ r', ((Real.sqrt M.γ)⁻¹ * rowWeight M r') *
              rowL2Sq (softmax (φ r')) (posSoftmax M r' (φ r')) =
              (Real.sqrt M.γ)⁻¹ * ∑ r', rowWeight M r' *
                rowL2Sq (softmax (φ r')) (posSoftmax M r' (φ r')) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r' _ => by ring)
          rw [hpull]; ring
      _ ≤ 2 * (M.γ ^ 2 * (Real.sqrt M.γ)⁻¹ + 1) *
            ∑ r, rowWeight M r * (4 * (zeroMass M (softmaxRowwise φ) r) ^ 2) := by
          have hsum_le : ∑ r, rowWeight M r * rowL2Sq (softmax (φ r)) (posSoftmax M r (φ r)) ≤
              ∑ r, rowWeight M r * (4 * (zeroMass M (softmaxRowwise φ) r) ^ 2) :=
            Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left
              (rowL2Sq_softmax_posSoftmax_le M φ r) (rowWeight_pos M r).le)
          have hfac : 0 ≤ 2 * (M.γ ^ 2 * (Real.sqrt M.γ)⁻¹ + 1) := by
            have := sqrt_gamma_pos M; positivity
          exact mul_le_mul_of_nonneg_left hsum_le hfac
      _ = 8 * (M.γ ^ 2 * (Real.sqrt M.γ)⁻¹ + 1) *
            ∑ r, rowWeight M r * (zeroMass M (softmaxRowwise φ) r) ^ 2 := by
          have h4 : ∑ r, rowWeight M r * (4 * (zeroMass M (softmaxRowwise φ) r) ^ 2) =
              4 * ∑ r, rowWeight M r * (zeroMass M (softmaxRowwise φ) r) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by ring)
          rw [h4]; ring
  have hyoung : ∑ r : Row nX nA, rowWeight M r * (∑ y : Fin nX, Δ r y * F r y) ≤
      (η / 2) * (∑ r : Row nX nA, rowWeight M r * rowL2Sq (posSoftmax M r (φ r)) (muStar M r)) +
      (1 / (2 * η)) * (∑ r : Row nX nA, rowWeight M r * (∑ y : Fin nX, (F r y) ^ 2)) := by
    have hpt : ∀ r y, Δ r y * F r y ≤ (η / 2) * (Δ r y) ^ 2 + (1 / (2 * η)) * (F r y) ^ 2 := by
      intro r y
      have hsq : 0 ≤ (Real.sqrt η * Δ r y - F r y / Real.sqrt η) ^ 2 := sq_nonneg _
      have hspos : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
      have hsq2 : (Real.sqrt η) ^ 2 = η := Real.sq_sqrt hη.le
      have hexp : (Real.sqrt η * Δ r y - F r y / Real.sqrt η) ^ 2 =
          η * (Δ r y) ^ 2 + (F r y) ^ 2 / η - 2 * (Δ r y * F r y) := by
        rw [sub_sq, mul_pow, div_pow, hsq2]
        have hmid : 2 * (Real.sqrt η * Δ r y) * (F r y / Real.sqrt η) = 2 * (Δ r y * F r y) := by
          field_simp [hspos]
        rw [hmid]; ring
      have hdiv : (F r y) ^ 2 / η = 2 * ((1 / (2 * η)) * (F r y) ^ 2) := by
        field_simp [hη.ne']
      linarith
    calc ∑ r : Row nX nA, rowWeight M r * (∑ y : Fin nX, Δ r y * F r y)
        ≤ ∑ r : Row nX nA, rowWeight M r *
            (∑ y : Fin nX, ((η / 2) * (Δ r y) ^ 2 + (1 / (2 * η)) * (F r y) ^ 2)) :=
          Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun y _ => hpt r y)) (rowWeight_pos M r).le)
      _ = (η / 2) * (∑ r, rowWeight M r * rowL2Sq (posSoftmax M r (φ r)) (muStar M r)) +
          (1 / (2 * η)) * (∑ r, rowWeight M r * ∑ y, (F r y) ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by unfold rowL2Sq; dsimp only [Δ]; ring)
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by ring)
  have hmulF := mul_le_mul_of_nonneg_left hF_sq (by positivity : (0 : ℝ) ≤ 1 / (2 * η))
  have halg : (1 / (2 * η)) * (8 * (M.γ ^ 2 * (Real.sqrt M.γ)⁻¹ + 1) *
      ∑ r : Row nX nA, rowWeight M r * (zeroMass M (softmaxRowwise φ) r) ^ 2) =
      ((4 * (M.γ ^ 2 * (Real.sqrt M.γ)⁻¹ + 1)) / η) *
        ∑ r : Row nX nA, rowWeight M r * (zeroMass M (softmaxRowwise φ) r) ^ 2 := by
    field_simp [hη.ne']; ring
  linarith

lemma LPos_condExp_second_order_general (M : TabularInstance nX nA) (j : ℕ) (φ : Logits nX nA) :
    (1 / 2) * ∑ r : Row nX nA, rowWeight M r *
      condExp M φ (fun ω => ∑ y : Fin nX, (stepUpdate M j φ ω r y - φ r y) ^ 2) ≤
      totalWeight M * (stepSize M j) ^ 2 := by
  have hrow : ∀ r : Row nX nA,
      condExp M φ (fun ω => ∑ y : Fin nX, (stepUpdate M j φ ω r y - φ r y) ^ 2) ≤
        2 * (stepSize M j) ^ 2 := by
    intro r
    have h := condExp_mono M φ (fun ω _ => deltaPhi_norm_sq_le M j φ ω r)
    rwa [condExp_const] at h
  calc (1 / 2) * ∑ r : Row nX nA, rowWeight M r *
          condExp M φ (fun ω => ∑ y : Fin nX, (stepUpdate M j φ ω r y - φ r y) ^ 2)
      ≤ (1 / 2) * ∑ r : Row nX nA, rowWeight M r * (2 * (stepSize M j) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hrow r) (rowWeight_pos M r).le))
          (by norm_num)
    _ = totalWeight M * (stepSize M j) ^ 2 := by
        unfold totalWeight; rw [← Finset.sum_mul]; ring

lemma LPos_condExp_second_order_det (M : TabularInstance nX nA) (hnoV : ¬ HasBackupVariance M)
    (j : ℕ) (φ : Logits nX nA) :
    (1 / 2) * ∑ r : Row nX nA, rowWeight M r *
      condExp M φ (fun ω => ∑ y : Fin nX, (stepUpdate M j φ ω r y - φ r y) ^ 2) ≤
      (stepSize M j) ^ 2 * (
        (2 * M.γ ^ 2 * (Real.sqrt M.γ)⁻¹ + 8) *
          (∑ r : Row nX nA, rowWeight M r * zeroMass M (softmaxRowwise φ) r) +
        2 * (∑ r : Row nX nA, rowWeight M r * rowL2Sq (posSoftmax M r (φ r)) (muStar M r))) := by
  have hpt_all : ∀ r : Row nX nA, ∀ (r' : Row nX nA) (y : Fin nX),
      0 < Q M r r' → 0 < muStar M r' y →
      ∀ z : Fin nX, (1 - M.γ) * indicator r'.1 z + M.γ * indicator y z = muStar M r z := by
    intro r
    apply (backupVar_eq_zero_iff_pointwise M r).mp
    intro v
    by_contra hne
    exact hnoV ⟨r, v, hne⟩
  have hrow : ∀ r : Row nX nA,
      (1 / 2) * condExp M φ (fun ω => ∑ z : Fin nX, (stepUpdate M j φ ω r z - φ r z) ^ 2) ≤
        (stepSize M j) ^ 2 * (
          2 * M.γ ^ 2 * (∑ r' : Row nX nA, Q M r r' * zeroMass M (softmaxRowwise φ) r') +
          2 * rowL2Sq (posSoftmax M r (φ r)) (muStar M r) +
          8 * (zeroMass M (softmaxRowwise φ) r) ^ 2) := by
    intro r
    have hfun : (fun ω => ∑ z : Fin nX, (stepUpdate M j φ ω r z - φ r z) ^ 2) =
        fun ω => (fun o : RowOutcome nX nA =>
          (stepSize M j) ^ 2 * ∑ z : Fin nX,
            ((1 - M.γ) * indicator o.1.1 z + M.γ * indicator o.2 z - softmax (φ r) z) ^ 2) (ω r) := by
      funext ω
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      unfold stepUpdate; ring
    rw [hfun, condExp_row_marginal M φ r (fun o : RowOutcome nX nA =>
      (stepSize M j) ^ 2 * ∑ z : Fin nX,
        ((1 - M.γ) * indicator o.1.1 z + M.γ * indicator o.2 z - softmax (φ r) z) ^ 2)]
    have hterm : ∀ o : RowOutcome nX nA,
        rowOutcomeProb M φ r o *
          ((stepSize M j) ^ 2 * ∑ z : Fin nX,
            ((1 - M.γ) * indicator o.1.1 z + M.γ * indicator o.2 z - softmax (φ r) z) ^ 2) ≤
        rowOutcomeProb M φ r o *
          ((stepSize M j) ^ 2 *
            (4 * M.γ ^ 2 * (if o.2 ∈ zeroSet M o.1 then 1 else 0) +
              2 * rowL2Sq (softmax (φ r)) (muStar M r))) := by
      intro o
      rcases eq_or_lt_of_le (Q_nonneg M r o.1) with hQ0 | hQpos
      · have hp0 : rowOutcomeProb M φ r o = 0 := by unfold rowOutcomeProb; rw [← hQ0, zero_mul]
        rw [hp0, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
          (rowOutcomeProb_nonneg M φ r o)
        rcases suppSet_nonempty M o.1 with ⟨y₁, hy₁⟩
        have hy₁_pos : 0 < muStar M o.1 y₁ := (mem_suppSet_iff M o.1 y₁).mp hy₁
        have hmu_r := hpt_all r o.1 y₁ hQpos hy₁_pos
        have hsplit : ∀ z : Fin nX,
            ((1 - M.γ) * indicator o.1.1 z + M.γ * indicator o.2 z - softmax (φ r) z) ^ 2 ≤
            2 * M.γ ^ 2 * (indicator o.2 z - indicator y₁ z) ^ 2 +
              2 * (softmax (φ r) z - muStar M r z) ^ 2 := by
          intro z
          have heq : (1 - M.γ) * indicator o.1.1 z + M.γ * indicator o.2 z - softmax (φ r) z =
              M.γ * (indicator o.2 z - indicator y₁ z) + (muStar M r z - softmax (φ r) z) := by
            linarith [hmu_r z]
          rw [heq]
          nlinarith [sq_nonneg (M.γ * (indicator o.2 z - indicator y₁ z) -
            (muStar M r z - softmax (φ r) z))]
        have hdiff_ind : ∑ z : Fin nX, (indicator o.2 z - indicator y₁ z) ^ 2 ≤
            2 * (if o.2 ∈ zeroSet M o.1 then 1 else 0) := by
          by_cases heq : o.2 = y₁
          · rw [heq]
            have h0 : ∑ z : Fin nX, (indicator y₁ z - indicator y₁ z) ^ 2 = 0 := by simp
            rw [h0]; split_ifs <;> norm_num
          · have hmem_zero : o.2 ∈ zeroSet M o.1 := by
              rw [mem_zeroSet_iff]
              by_contra hne0
              have hpos2 : 0 < muStar M o.1 o.2 :=
                lt_of_le_of_ne (muStar_nonneg M o.1 o.2) (Ne.symm hne0)
              have h1 := hpt_all r o.1 o.2 hQpos hpos2 y₁
              have h2 := hmu_r y₁
              have hind1 : indicator y₁ y₁ = 1 := by simp [indicator]
              have hind2 : indicator o.2 y₁ = 0 := by simp [indicator, heq]
              rw [hind1] at h2
              rw [hind2] at h1
              linarith [M.hγ_pos]
            rw [if_pos hmem_zero, mul_one]
            have hle2 : ∀ z : Fin nX, (indicator o.2 z - indicator y₁ z) ^ 2 ≤
                indicator o.2 z + indicator y₁ z := by
              intro z; unfold indicator; split_ifs <;> norm_num
            calc ∑ z : Fin nX, (indicator o.2 z - indicator y₁ z) ^ 2
                ≤ ∑ z : Fin nX, (indicator o.2 z + indicator y₁ z) := Finset.sum_le_sum (fun z _ => hle2 z)
              _ = (∑ z : Fin nX, indicator o.2 z) + (∑ z : Fin nX, indicator y₁ z) := Finset.sum_add_distrib
              _ = 2 := by simp [indicator]; norm_num
        calc ∑ z : Fin nX, ((1 - M.γ) * indicator o.1.1 z + M.γ * indicator o.2 z - softmax (φ r) z) ^ 2
            ≤ ∑ z : Fin nX, (2 * M.γ ^ 2 * (indicator o.2 z - indicator y₁ z) ^ 2 +
                2 * (softmax (φ r) z - muStar M r z) ^ 2) := Finset.sum_le_sum (fun z _ => hsplit z)
          _ = 2 * M.γ ^ 2 * (∑ z : Fin nX, (indicator o.2 z - indicator y₁ z) ^ 2) +
                2 * rowL2Sq (softmax (φ r)) (muStar M r) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
          _ ≤ 4 * M.γ ^ 2 * (if o.2 ∈ zeroSet M o.1 then 1 else 0) +
                2 * rowL2Sq (softmax (φ r)) (muStar M r) := by
              nlinarith [mul_le_mul_of_nonneg_left hdiff_ind (by positivity : 0 ≤ 2 * M.γ ^ 2)]
    have hsum_le := Finset.sum_le_sum (fun o (_ : o ∈ Finset.univ) => hterm o)
    have hrhs_eval : ∑ o : RowOutcome nX nA, rowOutcomeProb M φ r o *
        ((stepSize M j) ^ 2 * (4 * M.γ ^ 2 * (if o.2 ∈ zeroSet M o.1 then 1 else 0) +
          2 * rowL2Sq (softmax (φ r)) (muStar M r))) =
        (stepSize M j) ^ 2 * (4 * M.γ ^ 2 * (∑ r' : Row nX nA, Q M r r' * zeroMass M (softmaxRowwise φ) r') +
          2 * rowL2Sq (softmax (φ r)) (muStar M r)) := by
      have hsplit : ∀ o : RowOutcome nX nA,
          rowOutcomeProb M φ r o * ((stepSize M j) ^ 2 *
            (4 * M.γ ^ 2 * (if o.2 ∈ zeroSet M o.1 then 1 else 0) +
              2 * rowL2Sq (softmax (φ r)) (muStar M r))) =
          (stepSize M j) ^ 2 * (4 * M.γ ^ 2) *
            (rowOutcomeProb M φ r o * (if o.2 ∈ zeroSet M o.1 then 1 else 0)) +
          (stepSize M j) ^ 2 * (2 * rowL2Sq (softmax (φ r)) (muStar M r)) *
            rowOutcomeProb M φ r o := fun o => by ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, rowOutcomeProb_sum M φ r, mul_one]
      have hzero_sum : ∑ o : RowOutcome nX nA,
          rowOutcomeProb M φ r o * (if o.2 ∈ zeroSet M o.1 then 1 else 0) =
          ∑ r' : Row nX nA, Q M r r' * zeroMass M (softmaxRowwise φ) r' := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun r' _ => ?_)
        unfold rowOutcomeProb zeroMass softmaxRowwise
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        have hite : ∀ y : Fin nX, softmax (φ r') y * (if y ∈ zeroSet M r' then 1 else 0) =
            if y ∈ zeroSet M r' then softmax (φ r') y else 0 := fun y => by split_ifs <;> ring
        simp_rw [hite, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext y; simp
      rw [hzero_sum]; ring
    rw [hrhs_eval] at hsum_le
    have htri := rowL2Sq_softmax_muStar_le M φ r
    have hmul_tri := mul_le_mul_of_nonneg_left htri (sq_nonneg (stepSize M j))
    linarith
  calc (1 / 2) * ∑ r : Row nX nA, rowWeight M r *
          condExp M φ (fun ω => ∑ y : Fin nX, (stepUpdate M j φ ω r y - φ r y) ^ 2)
      = ∑ r : Row nX nA, rowWeight M r *
          ((1 / 2) * condExp M φ (fun ω => ∑ y : Fin nX, (stepUpdate M j φ ω r y - φ r y) ^ 2)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by ring)
    _ ≤ ∑ r : Row nX nA, rowWeight M r * ((stepSize M j) ^ 2 * (
          2 * M.γ ^ 2 * (∑ r' : Row nX nA, Q M r r' * zeroMass M (softmaxRowwise φ) r') +
          2 * rowL2Sq (posSoftmax M r (φ r)) (muStar M r) +
          8 * (zeroMass M (softmaxRowwise φ) r) ^ 2)) :=
        Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hrow r) (rowWeight_pos M r).le)
    _ = (stepSize M j) ^ 2 * (
          2 * M.γ ^ 2 * (∑ r', (∑ r, rowWeight M r * Q M r r') * zeroMass M (softmaxRowwise φ) r') +
          2 * (∑ r, rowWeight M r * rowL2Sq (posSoftmax M r (φ r)) (muStar M r)) +
          8 * (∑ r, rowWeight M r * (zeroMass M (softmaxRowwise φ) r) ^ 2)) := by
        have h1 : ∀ r, rowWeight M r * ((stepSize M j) ^ 2 * (
            2 * M.γ ^ 2 * (∑ r', Q M r r' * zeroMass M (softmaxRowwise φ) r') +
            2 * rowL2Sq (posSoftmax M r (φ r)) (muStar M r) +
            8 * (zeroMass M (softmaxRowwise φ) r) ^ 2)) =
            (stepSize M j) ^ 2 * (
              2 * M.γ ^ 2 * (∑ r', rowWeight M r * Q M r r' * zeroMass M (softmaxRowwise φ) r') +
              2 * (rowWeight M r * rowL2Sq (posSoftmax M r (φ r)) (muStar M r)) +
              8 * (rowWeight M r * (zeroMass M (softmaxRowwise φ) r) ^ 2)) := fun r => by
          have hp : rowWeight M r * ∑ r', Q M r r' * zeroMass M (softmaxRowwise φ) r' =
              ∑ r', rowWeight M r * Q M r r' * zeroMass M (softmaxRowwise φ) r' := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r' _ => by ring)
          rw [← hp]; ring
        simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1; congr 1; congr 1; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun r' _ => by rw [← Finset.sum_mul])
    _ ≤ (stepSize M j) ^ 2 * (
          (2 * M.γ ^ 2 * (Real.sqrt M.γ)⁻¹ + 8) *
            (∑ r, rowWeight M r * zeroMass M (softmaxRowwise φ) r) +
          2 * (∑ r, rowWeight M r * rowL2Sq (posSoftmax M r (φ r)) (muStar M r))) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hq : ∑ r', (∑ r, rowWeight M r * Q M r r') * zeroMass M (softmaxRowwise φ) r' ≤
            (Real.sqrt M.γ)⁻¹ * ∑ r', rowWeight M r' * zeroMass M (softmaxRowwise φ) r' := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun r' _ => ?_)
          have hzm0 : 0 ≤ zeroMass M (softmaxRowwise φ) r' :=
            zeroMass_nonneg M (μ := softmaxRowwise φ) (fun r'' y => softmax_nonneg M.hnX (φ r'') y) r'
          calc (∑ r, rowWeight M r * Q M r r') * zeroMass M (softmaxRowwise φ) r'
              ≤ ((Real.sqrt M.γ)⁻¹ * rowWeight M r') * zeroMass M (softmaxRowwise φ) r' :=
                mul_le_mul_of_nonneg_right (rowWeight_Q_le M r') hzm0
            _ = (Real.sqrt M.γ)⁻¹ * (rowWeight M r' * zeroMass M (softmaxRowwise φ) r') := by ring
        have hsq_le : ∑ r, rowWeight M r * (zeroMass M (softmaxRowwise φ) r) ^ 2 ≤
            ∑ r, rowWeight M r * zeroMass M (softmaxRowwise φ) r := by
          refine Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left ?_ (rowWeight_pos M r).le)
          have h0 : 0 ≤ zeroMass M (softmaxRowwise φ) r :=
            zeroMass_nonneg M (μ := softmaxRowwise φ) (fun r'' y => softmax_nonneg M.hnX (φ r'') y) r
          have h1 : zeroMass M (softmaxRowwise φ) r ≤ 1 :=
            zeroMass_le_one M (μ := softmaxRowwise φ) (fun r'' y => softmax_nonneg M.hnX (φ r'') y)
              (fun r'' => softmax_sum M.hnX (φ r'')) r
          nlinarith
        linarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * M.γ ^ 2)]

lemma linear_decay_recursion {z α : ℕ → ℝ} {lam B : ℝ} {m k : ℕ}
    (hlam : 0 < lam) (hB : 0 ≤ B) (hmk : m ≤ k) (hzm : 0 ≤ z m)
    (hα0 : ∀ j, m ≤ j → j < k → 0 ≤ α j)
    (hα1 : ∀ j, m ≤ j → j < k → lam * α j ≤ 1)
    (hrec : ∀ j, m ≤ j → j < k → z (j + 1) ≤ (1 - lam * α j) * z j + α j * B) :
    z k ≤ z m * Real.exp (-lam * ∑ j ∈ Finset.Ico m k, α j) + B / lam := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  clear hmk
  induction d with
  | zero =>
    simp only [add_zero, Finset.Ico_self, Finset.sum_empty, mul_zero, Real.exp_zero, mul_one]
    have : 0 ≤ B / lam := div_nonneg hB hlam.le
    linarith
  | succ d ih =>
    have hrec_prev := ih
      (fun j hmj hjd => hα0 j hmj (by omega))
      (fun j hmj hjd => hα1 j hmj (by omega))
      (fun j hmj hjd => hrec j hmj (by omega))
    set j := m + d
    have hmj : m ≤ j := by omega
    have hjk : j < m + (d + 1) := by omega
    have h1_nonneg : 0 ≤ 1 - lam * α j := by linarith [hα1 j hmj hjk]
    have hstep := hrec j hmj hjk
    have h1 : z (j + 1) ≤
        (1 - lam * α j) * (z m * Real.exp (-lam * ∑ i ∈ Finset.Ico m j, α i) + B / lam) +
          α j * B := by
      have hmul := mul_le_mul_of_nonneg_left hrec_prev h1_nonneg
      linarith
    have hcancel : (1 - lam * α j) * (z m * Real.exp (-lam * ∑ i ∈ Finset.Ico m j, α i) + B / lam) +
        α j * B =
        (1 - lam * α j) * (z m * Real.exp (-lam * ∑ i ∈ Finset.Ico m j, α i)) + B / lam := by
      field_simp [hlam.ne']; ring
    have hexp_le : 1 - lam * α j ≤ Real.exp (-lam * α j) := by
      have := Real.add_one_le_exp (-lam * α j); linarith
    have hmul_exp : (1 - lam * α j) * (z m * Real.exp (-lam * ∑ i ∈ Finset.Ico m j, α i)) ≤
        Real.exp (-lam * α j) * (z m * Real.exp (-lam * ∑ i ∈ Finset.Ico m j, α i)) :=
      mul_le_mul_of_nonneg_right hexp_le (mul_nonneg hzm (Real.exp_pos _).le)
    have hsum_ico : ∑ i ∈ Finset.Ico m (j + 1), α i = (∑ i ∈ Finset.Ico m j, α i) + α j :=
      Finset.sum_Ico_succ_top hmj α
    have hcombine : Real.exp (-lam * α j) * (z m * Real.exp (-lam * ∑ i ∈ Finset.Ico m j, α i)) =
        z m * Real.exp (-lam * ∑ i ∈ Finset.Ico m (j + 1), α i) := by
      rw [hsum_ico, mul_add, Real.exp_add]; ring
    have hidx : m + (d + 1) = j + 1 := by omega
    rw [hidx]
    linarith

lemma totalErr_eq_zero_of_card_one (M : TabularInstance nX nA) (h1 : nX = 1) (k : ℕ) :
    totalErr M k = 0 := by
  unfold totalErr expAt
  refine Finset.sum_eq_zero (fun p _ => ?_)
  have hsum0 : ∑ r : Row nX nA, rowL2Sq (muAt M p r) (muStar M r) = 0 := by
    refine Finset.sum_eq_zero (fun r _ => ?_)
    unfold rowL2Sq
    refine Finset.sum_eq_zero (fun y _ => ?_)
    have hy0 : ∀ z : Fin nX, z = y := fun z => Fin.ext (by omega)
    have hmu1 : muAt M p r y = 1 := by
      have hs := softmax_sum M.hnX (phiAt M p r)
      have huniv : (Finset.univ : Finset (Fin nX)) = {y} := by
        ext z; simp [hy0 z]
      rw [huniv, Finset.sum_singleton] at hs
      exact hs
    have hstar1 : muStar M r y = 1 := by
      have hs := muStar_sum M r
      have huniv : (Finset.univ : Finset (Fin nX)) = {y} := by
        ext z; simp [hy0 z]
      rw [huniv, Finset.sum_singleton] at hs
      exact hs
    rw [hmu1, hstar1]; ring
  dsimp only
  rw [hsum0, mul_zero]

lemma superPolySmall_exp_rpow {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    IsSuperPolySmall (fun k => Real.exp (-a * (k : ℝ) ^ q)) := by
  have hcombo := superPolySmall_exp_combo (by norm_num : (0 : ℝ) < 1) ha hq
  intro p ε hε
  rcases hcombo p ε hε with ⟨K, hK⟩
  refine ⟨K, fun k hk => ?_⟩
  have hle : Real.exp (-a * (k : ℝ) ^ q) ≤
      Real.exp (-1 * (Real.log (k : ℝ)) ^ 2) + 2 * Real.exp (-a * (k : ℝ) ^ q) := by
    linarith [Real.exp_pos (-1 * (Real.log (k : ℝ)) ^ 2), Real.exp_pos (-a * (k : ℝ) ^ q)]
  exact le_trans hle (hK k hk)

def upperRate (M : TabularInstance nX nA) (k : ℕ) : ℝ := by
  classical
  exact (if HasZeroTarget M then (k : ℝ) ^ (-(2 * (1 - M.b))) else 0) +
    (if HasBackupVariance M then (k : ℝ) ^ (-M.b) else 0)

lemma upperRate_nonneg (M : TabularInstance nX nA) (k : ℕ) : 0 ≤ upperRate M k := by
  unfold upperRate
  classical
  have h1 : 0 ≤ (if HasZeroTarget M then (k : ℝ) ^ (-(2 * (1 - M.b))) else 0) := by
    split_ifs
    · exact Real.rpow_nonneg (Nat.cast_nonneg k) _
    · exact le_rfl
  have h2 : 0 ≤ (if HasBackupVariance M then (k : ℝ) ^ (-M.b) else 0) := by
    split_ifs
    · exact Real.rpow_nonneg (Nat.cast_nonneg k) _
    · exact le_rfl
  linarith

lemma inv_le_upperRate (M : TabularInstance nX nA) (hZV : HasZeroTarget M ∨ HasBackupVariance M)
    {k : ℕ} (hk1 : 1 ≤ k) : (k : ℝ) ^ (-1 : ℝ) ≤ upperRate M k := by
  unfold upperRate
  classical
  have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have h1 : 0 ≤ (if HasZeroTarget M then (k : ℝ) ^ (-(2 * (1 - M.b))) else 0) := by
    split_ifs
    · exact Real.rpow_nonneg (Nat.cast_nonneg k) _
    · exact le_rfl
  have h2 : 0 ≤ (if HasBackupVariance M then (k : ℝ) ^ (-M.b) else 0) := by
    split_ifs
    · exact Real.rpow_nonneg (Nat.cast_nonneg k) _
    · exact le_rfl
  rcases hZV with hZ | hV
  · rw [if_pos hZ]
    have hr := Real.rpow_le_rpow_of_exponent_le hk1' (by linarith [M.hb_gt] : (-1 : ℝ) ≤ -(2 * (1 - M.b)))
    linarith
  · rw [if_pos hV]
    have hr := Real.rpow_le_rpow_of_exponent_le hk1' (by linarith [M.hb_lt] : (-1 : ℝ) ≤ -M.b)
    linarith

lemma LPos_condExp_one_step (M : TabularInstance nX nA) (j : ℕ) (φ : Logits nX nA)
    (hloc : ∀ r : Row nX nA, rowL1 (softmax (φ r)) (muStar M r) ≤ pMin M / 2)
    (hα_eta : stepSize M j ≤ (1 - (qGamma M) ^ 3) / 8) :
    condExp M φ (fun ω => LPos M (stepUpdate M j φ ω)) ≤
      (1 - (((1 - (qGamma M) ^ 3) * pMin M) / 8) * stepSize M j) * LPos M φ +
      stepSize M j * (
        ((4 * (M.γ ^ 2 * (Real.sqrt M.γ)⁻¹ + 1)) / (1 - (qGamma M) ^ 3)) * totalWeight M *
          (∑ r : Row nX nA, (zeroMass M (softmaxRowwise φ) r) ^ 2) +
        (by classical exact if HasBackupVariance M then totalWeight M * stepSize M j
         else (2 * M.γ ^ 2 * (Real.sqrt M.γ)⁻¹ + 8) * totalWeight M * stepSize M j *
           (∑ r : Row nX nA, zeroMass M (softmaxRowwise φ) r))) := by
  classical
  have hpmin : 0 < pMin M := pMin_pos M
  have hη : 0 < 1 - (qGamma M) ^ 3 := one_sub_qGamma_cube_pos M
  have hα0 : 0 ≤ stepSize M j := stepSize_nonneg M j
  have hrowW_le : ∀ r : Row nX nA, rowWeight M r ≤ totalWeight M := fun r => by
    unfold totalWeight
    exact Finset.single_le_sum (fun r' _ => (rowWeight_pos M r').le) (Finset.mem_univ r)
  have hstep_smooth : ∀ ω : StepOutcome nX nA, 0 < stepProb M φ ω →
      LPos M (stepUpdate M j φ ω) ≤
        LPos M φ +
        (∑ r : Row nX nA, rowWeight M r *
          (∑ y : Fin nX, (posSoftmax M r (φ r) y - muStar M r y) *
            (stepUpdate M j φ ω r y - φ r y))) +
        (1 / 2) * ∑ r : Row nX nA, rowWeight M r *
          (∑ y : Fin nX, (stepUpdate M j φ ω r y - φ r y) ^ 2) := by
    intro ω _
    have hrow : ∀ r : Row nX nA,
        posKLRow M r (stepUpdate M j φ ω r) - posKLRow M r (φ r) ≤
          (∑ y : Fin nX, (posSoftmax M r (φ r) y - muStar M r y) *
            (stepUpdate M j φ ω r y - φ r y)) +
          (1 / 2) * ∑ y : Fin nX, (stepUpdate M j φ ω r y - φ r y) ^ 2 := by
      intro r
      have hfun : stepUpdate M j φ ω r =
          fun y => φ r y + (stepUpdate M j φ ω r y - φ r y) := by
        funext y; ring
      conv_lhs => rw [hfun]
      exact posKLRow_smooth M r (φ r) (fun y => stepUpdate M j φ ω r y - φ r y)
    have hsum : LPos M (stepUpdate M j φ ω) - LPos M φ ≤
        (∑ r : Row nX nA, rowWeight M r *
          (∑ y : Fin nX, (posSoftmax M r (φ r) y - muStar M r y) *
            (stepUpdate M j φ ω r y - φ r y))) +
        (1 / 2) * ∑ r : Row nX nA, rowWeight M r *
          (∑ y : Fin nX, (stepUpdate M j φ ω r y - φ r y) ^ 2) := by
      unfold LPos
      rw [← Finset.sum_sub_distrib]
      calc ∑ r : Row nX nA, (rowWeight M r * posKLRow M r (stepUpdate M j φ ω r) -
              rowWeight M r * posKLRow M r (φ r))
          = ∑ r : Row nX nA, rowWeight M r *
              (posKLRow M r (stepUpdate M j φ ω r) - posKLRow M r (φ r)) :=
            Finset.sum_congr rfl (fun r _ => by ring)
        _ ≤ ∑ r : Row nX nA, rowWeight M r *
              ((∑ y : Fin nX, (posSoftmax M r (φ r) y - muStar M r y) *
                  (stepUpdate M j φ ω r y - φ r y)) +
                (1 / 2) * ∑ y : Fin nX, (stepUpdate M j φ ω r y - φ r y) ^ 2) :=
            Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hrow r) (rowWeight_pos M r).le)
        _ = _ := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by ring)
    linarith
  have hce_le : condExp M φ (fun ω => LPos M (stepUpdate M j φ ω)) ≤
      LPos M φ +
      (∑ r : Row nX nA, rowWeight M r *
        (∑ y : Fin nX, (posSoftmax M r (φ r) y - muStar M r y) *
          condExp M φ (fun ω => stepUpdate M j φ ω r y - φ r y))) +
      (1 / 2) * ∑ r : Row nX nA, rowWeight M r *
        condExp M φ (fun ω => ∑ y : Fin nX, (stepUpdate M j φ ω r y - φ r y) ^ 2) := by
    have h1 := condExp_mono M φ hstep_smooth
    rw [condExp_add, condExp_add, condExp_const, condExp_sum, condExp_const_mul, condExp_sum] at h1
    have hlin : ∑ r : Row nX nA, condExp M φ (fun ω => rowWeight M r *
        ∑ y : Fin nX, (posSoftmax M r (φ r) y - muStar M r y) *
          (stepUpdate M j φ ω r y - φ r y)) =
        ∑ r : Row nX nA, rowWeight M r *
          ∑ y : Fin nX, (posSoftmax M r (φ r) y - muStar M r y) *
            condExp M φ (fun ω => stepUpdate M j φ ω r y - φ r y) := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [condExp_const_mul, condExp_sum]
      congr 1
      exact Finset.sum_congr rfl (fun y _ => condExp_const_mul M _ _ _)
    have hquad : ∑ r : Row nX nA, condExp M φ (fun ω => rowWeight M r *
        ∑ y : Fin nX, (stepUpdate M j φ ω r y - φ r y) ^ 2) =
        ∑ r : Row nX nA, rowWeight M r *
          condExp M φ (fun ω => ∑ y : Fin nX, (stepUpdate M j φ ω r y - φ r y) ^ 2) :=
      Finset.sum_congr rfl (fun r _ => condExp_const_mul M _ _ _)
    rw [hlin, hquad] at h1
    exact h1
  set SΔ := ∑ r : Row nX nA, rowWeight M r * rowL2Sq (posSoftmax M r (φ r)) (muStar M r)
  have hSΔ0 : 0 ≤ SΔ := Finset.sum_nonneg (fun r _ =>
    mul_nonneg (rowWeight_pos M r).le (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  set lam := ((1 - (qGamma M) ^ 3) * pMin M) / 8
  have hlam : 0 < lam := by positivity
  set C1 := (4 * (M.γ ^ 2 * (Real.sqrt M.γ)⁻¹ + 1)) / (1 - (qGamma M) ^ 3)
  have hC1 : 0 < C1 := by have := sqrt_gamma_pos M; positivity
  set C2 := 2 * M.γ ^ 2 * (Real.sqrt M.γ)⁻¹ + 8
  have hC2 : 0 < C2 := by have := sqrt_gamma_pos M; positivity
  have hLPos_le_SΔ : LPos M φ ≤ (2 / pMin M) * SΔ := by
    unfold LPos
    dsimp only [SΔ]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun r _ => ?_)
    have h1 := posKLRow_le_quad_on_loc M φ r (hloc r)
    have hmul := mul_le_mul_of_nonneg_left h1 (rowWeight_pos M r).le
    linarith only [hmul]
  have hlam_SΔ : lam * LPos M φ ≤ ((1 - (qGamma M) ^ 3) / 4) * SΔ := by
    have hmul := mul_le_mul_of_nonneg_left hLPos_le_SΔ hlam.le
    have halg : lam * ((2 / pMin M) * SΔ) = ((1 - (qGamma M) ^ 3) / 4) * SΔ := by
      dsimp only [lam]; field_simp [hpmin.ne']; ring
    linarith only [hmul, halg]
  have hfirst := LPos_condExp_first_order M j φ
  have hzm2_le : ∑ r : Row nX nA, rowWeight M r * (zeroMass M (softmaxRowwise φ) r) ^ 2 ≤
      totalWeight M * ∑ r : Row nX nA, (zeroMass M (softmaxRowwise φ) r) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_right (hrowW_le r) (sq_nonneg _))
  have hzm1_le : ∑ r : Row nX nA, rowWeight M r * zeroMass M (softmaxRowwise φ) r ≤
      totalWeight M * ∑ r : Row nX nA, zeroMass M (softmaxRowwise φ) r := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_right (hrowW_le r) ?_)
    exact zeroMass_nonneg M (μ := softmaxRowwise φ) (fun r' y => softmax_nonneg M.hnX (φ r') y) r
  have h1 : stepSize M j * (C1 * ∑ r, rowWeight M r * (zeroMass M (softmaxRowwise φ) r) ^ 2) ≤
      stepSize M j * (C1 * totalWeight M * ∑ r, (zeroMass M (softmaxRowwise φ) r) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hzm2_le (mul_nonneg hα0 hC1.le)
    linarith only [this]
  have hlam_α : stepSize M j * (lam * LPos M φ) ≤ stepSize M j * (((1 - (qGamma M) ^ 3) / 4) * SΔ) :=
    mul_le_mul_of_nonneg_left hlam_SΔ hα0
  by_cases hV : HasBackupVariance M
  · simp only [hV, ↓reduceIte]
    have hsec := LPos_condExp_second_order_general M j φ
    have h3 : 0 ≤ stepSize M j * (((1 - (qGamma M) ^ 3) / 4) * SΔ) := by positivity
    have hr1 : stepSize M j * (-((1 - (qGamma M) ^ 3) / 2) * SΔ +
        C1 * ∑ r, rowWeight M r * (zeroMass M (softmaxRowwise φ) r) ^ 2) =
        -(stepSize M j * (((1 - (qGamma M) ^ 3) / 4) * SΔ)) -
        stepSize M j * (((1 - (qGamma M) ^ 3) / 4) * SΔ) +
        stepSize M j * (C1 * ∑ r, rowWeight M r * (zeroMass M (softmaxRowwise φ) r) ^ 2) := by ring
    have hr2 : (1 - lam * stepSize M j) * LPos M φ +
        stepSize M j * (C1 * totalWeight M * ∑ r, (zeroMass M (softmaxRowwise φ) r) ^ 2 +
          totalWeight M * stepSize M j) =
        LPos M φ - stepSize M j * (lam * LPos M φ) +
        stepSize M j * (C1 * totalWeight M * ∑ r, (zeroMass M (softmaxRowwise φ) r) ^ 2) +
        totalWeight M * (stepSize M j) ^ 2 := by ring
    dsimp only [C1, lam] at hr1 hr2 h1 hlam_α hfirst ⊢
    linarith only [hce_le, hfirst, hsec, h1, hlam_α, h3, hr1, hr2]
  · simp only [hV, ↓reduceIte]
    have hsec := LPos_condExp_second_order_det M hV j φ
    have h2 : (stepSize M j) ^ 2 * (C2 * ∑ r, rowWeight M r * zeroMass M (softmaxRowwise φ) r) ≤
        stepSize M j * (C2 * totalWeight M * stepSize M j * ∑ r, zeroMass M (softmaxRowwise φ) r) := by
      have := mul_le_mul_of_nonneg_left hzm1_le (mul_nonneg (sq_nonneg (stepSize M j)) hC2.le)
      linarith only [this]
    have h3 : (stepSize M j) ^ 2 * (2 * SΔ) ≤ stepSize M j * (((1 - (qGamma M) ^ 3) / 4) * SΔ) := by
      have := mul_le_mul_of_nonneg_left hα_eta
        (mul_nonneg hα0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hSΔ0))
      linarith only [this]
    have hr1 : stepSize M j * (-((1 - (qGamma M) ^ 3) / 2) * SΔ +
        C1 * ∑ r, rowWeight M r * (zeroMass M (softmaxRowwise φ) r) ^ 2) =
        -(stepSize M j * (((1 - (qGamma M) ^ 3) / 4) * SΔ)) -
        stepSize M j * (((1 - (qGamma M) ^ 3) / 4) * SΔ) +
        stepSize M j * (C1 * ∑ r, rowWeight M r * (zeroMass M (softmaxRowwise φ) r) ^ 2) := by ring
    have hr2 : (stepSize M j) ^ 2 * (C2 * ∑ r, rowWeight M r * zeroMass M (softmaxRowwise φ) r + 2 * SΔ) =
        (stepSize M j) ^ 2 * (C2 * ∑ r, rowWeight M r * zeroMass M (softmaxRowwise φ) r) +
        (stepSize M j) ^ 2 * (2 * SΔ) := by ring
    have hr3 : (1 - lam * stepSize M j) * LPos M φ +
        stepSize M j * (C1 * totalWeight M * ∑ r, (zeroMass M (softmaxRowwise φ) r) ^ 2 +
          C2 * totalWeight M * stepSize M j * ∑ r, zeroMass M (softmaxRowwise φ) r) =
        LPos M φ - stepSize M j * (lam * LPos M φ) +
        stepSize M j * (C1 * totalWeight M * ∑ r, (zeroMass M (softmaxRowwise φ) r) ^ 2) +
        stepSize M j * (C2 * totalWeight M * stepSize M j * ∑ r, zeroMass M (softmaxRowwise φ) r) := by ring
    dsimp only [C1, C2, lam] at hr1 hr2 hr3 h1 h2 hlam_α hfirst hsec ⊢
    linarith only [hce_le, hfirst, hsec, h1, h2, h3, hlam_α, hr1, hr2, hr3]

-- Proposition 4: Universal upper bound on totalErr
theorem universal_upper_bound (M : TabularInstance nX nA) :
    IsBigO (totalErr M) (upperRate M) := by
  classical
  by_cases h1 : nX = 1
  · refine ⟨1, by norm_num, 0, fun k _ => ?_⟩
    rw [totalErr_eq_zero_of_card_one M h1 k, one_mul]
    exact upperRate_nonneg M k
  · have hZV : HasZeroTarget M ∨ HasBackupVariance M := by
      by_contra hneither
      push_neg at hneither
      exact h1 ((not_Z_and_not_V_iff_card_one M).mp hneither)
    have hW : 0 < totalWeight M := totalWeight_pos M
    have hpmin : 0 < pMin M := pMin_pos M
    have hη : 0 < 1 - (qGamma M) ^ 3 := one_sub_qGamma_cube_pos M
    have hcpos : 0 < M.c := M.hc_pos
    have hNpos : (0 : ℝ) < (Fintype.card (Row nX nA) : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact_mod_cast Nat.mul_pos M.hnX M.hnA
    let δ₂ := pMin M / 2
    have hδ₂ : 0 < δ₂ := by positivity
    let lam := ((1 - (qGamma M) ^ 3) * pMin M) / 8
    have hlam : 0 < lam := by positivity
    let C1 := (4 * (M.γ ^ 2 * (Real.sqrt M.γ)⁻¹ + 1)) / (1 - (qGamma M) ^ 3)
    have hC1 : 0 < C1 := by have := sqrt_gamma_pos M; positivity
    let C2 := 2 * M.γ ^ 2 * (Real.sqrt M.γ)⁻¹ + 8
    have hC2 : 0 < C2 := by have := sqrt_gamma_pos M; positivity
    rcases exists_stepSize_le M (ε := min ((1 - (qGamma M) ^ 3) / 8) (1 / (2 * lam)))
      (lt_min (by positivity) (by positivity)) with ⟨J₃, hJ₃⟩
    rcases high_prob_localization_superPolySmall M hδ₂ 1 1 (by norm_num) with ⟨K_loc, hK_loc⟩
    rcases superPolySmall_exp_rpow (a := lam * (3 * M.c / 4)) (q := 1 - M.b)
      (by positivity) (by linarith [M.hb_lt]) 1 1 (by norm_num) with ⟨K_exp, hK_exp⟩
    rcases zero_entry_upper_bound_sq M with ⟨C_z2, hC_z2, K_z2, hK_z2⟩
    rcases zero_entry_upper_bound_lin M with ⟨C_z1, hC_z1, K_z1, hK_z1⟩
    let B_const :=
      C1 * totalWeight M * C_z2 * (8 : ℝ) ^ (2 * (1 - M.b)) +
      totalWeight M * M.c * (8 : ℝ) ^ M.b +
      C2 * totalWeight M * M.c * C_z1 * 8
    have hB_const : 0 < B_const := by
      have : 0 < (8 : ℝ) ^ (2 * (1 - M.b)) := Real.rpow_pos_of_pos (by norm_num) _
      have : 0 < (8 : ℝ) ^ M.b := Real.rpow_pos_of_pos (by norm_num) _
      positivity
    let C_final :=
      4 * (Fintype.card (Row nX nA) : ℝ) * ((4 / pMin M) * totalWeight M + B_const / lam) +
      8 * C_z2 + 2 * (Fintype.card (Row nX nA) : ℝ)
    have hC_final : 0 < C_final := by positivity
    let K₀ := max (max 16 (4 * J₃ + 4))
      (max (max K_loc K_exp) (max (4 * K_z2 + 4) (4 * K_z1 + 4)))
    refine ⟨C_final, hC_final, K₀, fun k hk => ?_⟩
    have hk16 : 16 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
    have hk4_ge_J3 : J₃ ≤ k / 4 := by
      have h : 4 * J₃ + 4 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
      omega
    have hk4_ge_Kz2 : K_z2 ≤ k / 4 := by
      have h : 4 * K_z2 + 4 ≤ k :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hk
      omega
    have hk4_ge_Kz1 : K_z1 ≤ k / 4 := by
      have h : 4 * K_z1 + 4 ≤ k :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hk
      omega
    have hk_loc : K_loc ≤ k :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hk
    have hk_exp : K_exp ≤ k :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hk
    have hk_Kz2 : K_z2 ≤ k := le_trans hk4_ge_Kz2 (by omega)
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hg_pos : 0 < upperRate M k :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hkpos _) (inv_le_upperRate M hZV (by omega))
    have hrpow_j_le : ∀ {j : ℕ} {q : ℝ}, k / 4 ≤ j → 0 ≤ q →
        (j : ℝ) ^ (-q) ≤ (8 : ℝ) ^ q * (k : ℝ) ^ (-q) := by
      intro j q hkj hq
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hjk8 : (k : ℝ) / 8 ≤ (j : ℝ) := by
        have hnat : k ≤ 8 * j := by omega
        have hreal : (k : ℝ) ≤ 8 * (j : ℝ) := by exact_mod_cast hnat
        linarith only [hreal]
      have hpow_le : ((k : ℝ) / 8) ^ q ≤ (j : ℝ) ^ q :=
        Real.rpow_le_rpow (by positivity) hjk8 hq
      have hpow_pos : 0 < ((k : ℝ) / 8) ^ q := Real.rpow_pos_of_pos (by positivity) q
      rw [Real.rpow_neg hj_pos.le, Real.rpow_neg hkpos.le]
      have hinv := inv_anti₀ hpow_pos hpow_le
      have hdiv : ((k : ℝ) / 8) ^ q = (k : ℝ) ^ q / (8 : ℝ) ^ q :=
        Real.div_rpow hkpos.le (by norm_num) q
      rw [hdiv, inv_div, div_eq_mul_inv] at hinv
      exact hinv
    let Z : ∀ j : ℕ, Path nX nA j → ℝ := fun j p =>
      if StillGood M δ₂ (k / 4) p then LPos M (phiAt M p) else 0
    let z : ℕ → ℝ := fun j => expAt M j (Z j)
    have hZ_nonneg : ∀ j p, 0 ≤ Z j p := fun j p => by
      dsimp only [Z]; split_ifs
      · exact LPos_nonneg M (phiAt M p)
      · exact le_rfl
    have hz_nonneg : ∀ j, 0 ≤ z j := fun j => expAt_nonneg M j (fun p _ => hZ_nonneg j p)
    have hzk4_le : z (k / 4) ≤ (4 / pMin M) * totalWeight M := by
      have hpt : ∀ p : Path nX nA (k / 4), 0 < pathProb M p →
          Z (k / 4) p ≤ (4 / pMin M) * totalWeight M := by
        intro p _
        dsimp only [Z]
        split_ifs with hgood
        · exact LPos_le_bound_on_loc M (phiAt M p) (StillGood_self_loc M δ₂ le_rfl p hgood)
        · positivity
      have h := expAt_mono M (k / 4) hpt
      rwa [expAt_const] at h
    have hz_rec : ∀ j : ℕ, k / 4 ≤ j → j < k →
        z (j + 1) ≤ (1 - lam * stepSize M j) * z j + stepSize M j * (B_const * upperRate M k) := by
      intro j hkj _
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hα_le_eta : stepSize M j ≤ (1 - (qGamma M) ^ 3) / 8 :=
        le_trans (hJ₃ j (le_trans hk4_ge_J3 hkj)) (min_le_left _ _)
      have hcond : ∀ h : Path nX nA j,
          condExp M (phiAt M h) (fun ω => Z (j + 1) (h, ω)) ≤
            (1 - lam * stepSize M j) * Z j h +
            stepSize M j * (
              C1 * totalWeight M * (∑ r : Row nX nA, (zeroMass M (muAt M h) r) ^ 2) +
              (if HasBackupVariance M then totalWeight M * stepSize M j
               else C2 * totalWeight M * stepSize M j *
                 (∑ r : Row nX nA, zeroMass M (muAt M h) r))) := by
        intro h
        by_cases hgood : StillGood M δ₂ (k / 4) h
        · have hZh : Z j h = LPos M (phiAt M h) := by dsimp only [Z]; exact if_pos hgood
          rw [hZh]
          have hpt_ω : ∀ ω : StepOutcome nX nA, 0 < stepProb M (phiAt M h) ω →
              Z (j + 1) (h, ω) ≤ LPos M (stepUpdate M j (phiAt M h) ω) := fun ω _ => by
            dsimp only [Z]; split_ifs
            · exact le_rfl
            · exact LPos_nonneg M _
          exact le_trans (condExp_mono M (phiAt M h) hpt_ω)
            (LPos_condExp_one_step M j (phiAt M h) (StillGood_self_loc M δ₂ hkj h hgood) hα_le_eta)
        · have hZh : Z j h = 0 := by dsimp only [Z]; exact if_neg hgood
          have hZnext : ∀ ω : StepOutcome nX nA, Z (j + 1) (h, ω) = 0 := fun ω => by
            dsimp only [Z]
            exact if_neg (fun hg => hgood (StillGood_step_imp M δ₂ (k / 4) h ω hg))
          rw [hZh]
          simp only [hZnext, condExp_const, mul_zero, zero_add]
          have hα0 := stepSize_nonneg M j
          have hsum2 : 0 ≤ ∑ r : Row nX nA, (zeroMass M (muAt M h) r) ^ 2 :=
            Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          have hsum1 : 0 ≤ ∑ r : Row nX nA, zeroMass M (muAt M h) r :=
            Finset.sum_nonneg (fun r _ =>
              zeroMass_nonneg M (μ := muAt M h) (fun r' y => softmax_nonneg M.hnX (phiAt M h r') y) r)
          have hif : 0 ≤ (if HasBackupVariance M then totalWeight M * stepSize M j
              else C2 * totalWeight M * stepSize M j * ∑ r : Row nX nA, zeroMass M (muAt M h) r) := by
            split_ifs <;> positivity
          positivity
      have hexp : z (j + 1) ≤ (1 - lam * stepSize M j) * z j +
          stepSize M j * (
            C1 * totalWeight M * expAt M j (fun h => ∑ r : Row nX nA, (zeroMass M (muAt M h) r) ^ 2) +
            (if HasBackupVariance M then totalWeight M * stepSize M j
             else C2 * totalWeight M * stepSize M j *
               expAt M j (fun h => ∑ r : Row nX nA, zeroMass M (muAt M h) r))) := by
        dsimp only [z]
        rw [expAt_step]
        have hm := expAt_mono M j (fun h _ => hcond h)
        rw [expAt_add, expAt_const_mul, expAt_const_mul, expAt_add, expAt_const_mul] at hm
        by_cases hV : HasBackupVariance M
        · simp only [hV, ↓reduceIte] at hm ⊢
          rwa [expAt_const] at hm
        · simp only [hV, ↓reduceIte] at hm ⊢
          rwa [expAt_const_mul] at hm
      have hterm1 : C1 * totalWeight M *
          expAt M j (fun h => ∑ r : Row nX nA, (zeroMass M (muAt M h) r) ^ 2) ≤
          (C1 * totalWeight M * C_z2 * (8 : ℝ) ^ (2 * (1 - M.b))) * upperRate M k := by
        by_cases hZ : HasZeroTarget M
        · have hz2 := hK_z2 j (le_trans hk4_ge_Kz2 hkj)
          have hpow := hrpow_j_le (q := 2 * (1 - M.b)) hkj (by linarith [M.hb_lt])
          have hg_ge : (k : ℝ) ^ (-(2 * (1 - M.b))) ≤ upperRate M k := by
            unfold upperRate; simp only [hZ, ↓reduceIte]
            have h2' : 0 ≤ (if HasBackupVariance M then (k : ℝ) ^ (-M.b) else 0) := by
              split_ifs
              · exact Real.rpow_nonneg (Nat.cast_nonneg k) _
              · exact le_rfl
            linarith only [h2']
          have h1 : expAt M j (fun h => ∑ r : Row nX nA, (zeroMass M (muAt M h) r) ^ 2) ≤
              C_z2 * ((8 : ℝ) ^ (2 * (1 - M.b)) * upperRate M k) :=
            le_trans hz2 (mul_le_mul_of_nonneg_left
              (le_trans hpow (mul_le_mul_of_nonneg_left hg_ge (Real.rpow_nonneg (by norm_num) _)))
              hC_z2.le)
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hC1.le hW.le)
          linarith only [h2]
        · have hzero : expAt M j (fun h => ∑ r : Row nX nA, (zeroMass M (muAt M h) r) ^ 2) = 0 := by
            unfold expAt
            refine Finset.sum_eq_zero (fun h _ => ?_)
            dsimp only
            have hsum0 : ∑ r : Row nX nA, (zeroMass M (muAt M h) r) ^ 2 = 0 :=
              Finset.sum_eq_zero (fun r _ => by rw [zeroMass_eq_zero_of_not_Z M hZ]; ring)
            rw [hsum0, mul_zero]
          rw [hzero, mul_zero]
          have : 0 ≤ (8 : ℝ) ^ (2 * (1 - M.b)) := Real.rpow_nonneg (by norm_num) _
          positivity
      have hα_le_j : stepSize M j ≤ M.c * (j : ℝ) ^ (-M.b) := by
        unfold stepSize
        refine mul_le_mul_of_nonneg_left ?_ hcpos.le
        rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (j + 1 : ℝ)), Real.rpow_neg hj_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hj_pos M.b)
          (Real.rpow_le_rpow hj_pos.le (by linarith) (by linarith [M.hb_gt]))
      have hterm2 : (if HasBackupVariance M then totalWeight M * stepSize M j
            else C2 * totalWeight M * stepSize M j *
              expAt M j (fun h => ∑ r : Row nX nA, zeroMass M (muAt M h) r)) ≤
          (totalWeight M * M.c * (8 : ℝ) ^ M.b + C2 * totalWeight M * M.c * C_z1 * 8) * upperRate M k := by
        have hpartA0 : 0 ≤ totalWeight M * M.c * (8 : ℝ) ^ M.b * upperRate M k := by
          have : 0 ≤ (8 : ℝ) ^ M.b := Real.rpow_nonneg (by norm_num) _
          positivity
        have hpartB0 : 0 ≤ C2 * totalWeight M * M.c * C_z1 * 8 * upperRate M k := by positivity
        by_cases hV : HasBackupVariance M
        · rw [if_pos hV]
          have hpow := hrpow_j_le (q := M.b) hkj (by linarith [M.hb_gt])
          have hg_ge : (k : ℝ) ^ (-M.b) ≤ upperRate M k := by
            unfold upperRate; simp only [hV, ↓reduceIte]
            have h1' : 0 ≤ (if HasZeroTarget M then (k : ℝ) ^ (-(2 * (1 - M.b))) else 0) := by
              split_ifs
              · exact Real.rpow_nonneg (Nat.cast_nonneg k) _
              · exact le_rfl
            linarith only [h1']
          have h1 : stepSize M j ≤ M.c * ((8 : ℝ) ^ M.b * upperRate M k) :=
            le_trans hα_le_j (mul_le_mul_of_nonneg_left
              (le_trans hpow (mul_le_mul_of_nonneg_left hg_ge (Real.rpow_nonneg (by norm_num) _)))
              hcpos.le)
          have h2 := mul_le_mul_of_nonneg_left h1 hW.le
          linarith only [h2, hpartB0]
        · rw [if_neg hV]
          have hz1 := hK_z1 j (le_trans hk4_ge_Kz1 hkj)
          have hprod : stepSize M j * expAt M j (fun h => ∑ r : Row nX nA, zeroMass M (muAt M h) r) ≤
              (M.c * (j : ℝ) ^ (-M.b)) * (C_z1 * (j : ℝ) ^ (-(1 - M.b))) := by
            have h0 : 0 ≤ expAt M j (fun h => ∑ r : Row nX nA, zeroMass M (muAt M h) r) :=
              expAt_nonneg M j (fun h _ => Finset.sum_nonneg (fun r _ =>
                zeroMass_nonneg M (μ := muAt M h) (fun r' y => softmax_nonneg M.hnX (phiAt M h r') y) r))
            exact mul_le_mul hα_le_j hz1 h0 (mul_nonneg hcpos.le (Real.rpow_nonneg hj_pos.le _))
          have hmul_pow : (j : ℝ) ^ (-M.b) * (j : ℝ) ^ (-(1 - M.b)) = (j : ℝ) ^ (-1 : ℝ) := by
            rw [← Real.rpow_add hj_pos]; congr 1; ring
          have hinv_j : (j : ℝ) ^ (-1 : ℝ) ≤ 8 * upperRate M k := by
            have h1 := hrpow_j_le (q := 1) hkj (by norm_num)
            rw [Real.rpow_one] at h1
            exact le_trans h1 (mul_le_mul_of_nonneg_left (inv_le_upperRate M hZV (by omega)) (by norm_num))
          have hprod2 : stepSize M j * expAt M j (fun h => ∑ r : Row nX nA, zeroMass M (muAt M h) r) ≤
              M.c * C_z1 * (8 * upperRate M k) := by
            have heq : (M.c * (j : ℝ) ^ (-M.b)) * (C_z1 * (j : ℝ) ^ (-(1 - M.b))) =
                M.c * C_z1 * (j : ℝ) ^ (-1 : ℝ) := by rw [← hmul_pow]; ring
            rw [heq] at hprod
            exact le_trans hprod (mul_le_mul_of_nonneg_left hinv_j (by positivity))
          have h3 := mul_le_mul_of_nonneg_left hprod2 (mul_nonneg hC2.le hW.le)
          linarith only [h3, hpartA0]
      have hbr : C1 * totalWeight M *
            expAt M j (fun h => ∑ r : Row nX nA, (zeroMass M (muAt M h) r) ^ 2) +
          (if HasBackupVariance M then totalWeight M * stepSize M j
           else C2 * totalWeight M * stepSize M j *
             expAt M j (fun h => ∑ r : Row nX nA, zeroMass M (muAt M h) r)) ≤
          B_const * upperRate M k := by
        have hB_eq : B_const * upperRate M k =
            (C1 * totalWeight M * C_z2 * (8 : ℝ) ^ (2 * (1 - M.b))) * upperRate M k +
            (totalWeight M * M.c * (8 : ℝ) ^ M.b + C2 * totalWeight M * M.c * C_z1 * 8) * upperRate M k := by
          dsimp only [B_const]; ring
        linarith only [hterm1, hterm2, hB_eq]
      have hmul := mul_le_mul_of_nonneg_left hbr (stepSize_nonneg M j)
      linarith only [hexp, hmul]
    have hzk_le : z k ≤ ((4 / pMin M) * totalWeight M + B_const / lam) * upperRate M k := by
      have hα1 : ∀ j, k / 4 ≤ j → j < k → lam * stepSize M j ≤ 1 := by
        intro j hkj _
        have hle := le_trans (hJ₃ j (le_trans hk4_ge_J3 hkj)) (min_le_right _ _)
        have hmul := mul_le_mul_of_nonneg_left hle hlam.le
        have heq : lam * (1 / (2 * lam)) = 1 / 2 := by field_simp [hlam.ne']
        linarith only [hmul, heq]
      have hlin := linear_decay_recursion hlam (mul_nonneg hB_const.le hg_pos.le)
        (by omega : k / 4 ≤ k) (hz_nonneg (k / 4))
        (fun j _ _ => stepSize_nonneg M j) hα1 hz_rec
      have hsum_α_ge : (3 * M.c / 4) * (k : ℝ) ^ (1 - M.b) ≤
          ∑ j ∈ Finset.Ico (k / 4) k, stepSize M j := by
        have hk4_le : k / 4 ≤ k := by omega
        have hsub := Gamma_sub_ge M hk4_le
        have hGdiff : Gamma M k - Gamma M (k / 4) = ∑ j ∈ Finset.Ico (k / 4) k, stepSize M j := by
          unfold Gamma
          have := Finset.sum_range_add_sum_Ico (fun j => stepSize M j) hk4_le
          linarith only [this]
        rw [← hGdiff]
        have hcard : (3 : ℝ) * (k : ℝ) / 4 ≤ ((k - k / 4 : ℕ) : ℝ) := by
          have hnat : 3 * k ≤ 4 * (k - k / 4) := by omega
          have hreal : (3 : ℝ) * (k : ℝ) ≤ 4 * ((k - k / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith only [hreal]
        have hrew_k : (k : ℝ) * (k : ℝ) ^ (-M.b) = (k : ℝ) ^ (1 - M.b) := by
          have heq : (1 : ℝ) + -M.b = 1 - M.b := by ring
          rw [← heq, Real.rpow_one_add' hkpos.le (by linarith [M.hb_lt])]
        have hlhs : (3 * M.c / 4) * (k : ℝ) ^ (1 - M.b) =
            M.c * (3 * (k : ℝ) / 4) * (k : ℝ) ^ (-M.b) := by rw [← hrew_k]; ring
        have h1 := mul_le_mul_of_nonneg_left hcard hcpos.le
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hkpos.le (-M.b))
        linarith only [hsub, hlhs, h2]
      have hexp_le : Real.exp (-lam * ∑ j ∈ Finset.Ico (k / 4) k, stepSize M j) ≤ upperRate M k := by
        have h1 : Real.exp (-lam * ∑ j ∈ Finset.Ico (k / 4) k, stepSize M j) ≤
            Real.exp (-(lam * (3 * M.c / 4)) * (k : ℝ) ^ (1 - M.b)) := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_left hsum_α_ge hlam.le
          linarith only [this]
        have h2 := hK_exp k hk_exp
        have h3 := inv_le_upperRate M hZV (k := k) (by omega)
        dsimp only at h2
        linarith only [h1, h2, h3]
      have hmul1 : z (k / 4) * Real.exp (-lam * ∑ j ∈ Finset.Ico (k / 4) k, stepSize M j) ≤
          ((4 / pMin M) * totalWeight M) * upperRate M k :=
        mul_le_mul hzk4_le hexp_le (Real.exp_pos _).le (by positivity)
      have hdiv_eq : B_const * upperRate M k / lam = (B_const / lam) * upperRate M k := by ring
      linarith only [hlin, hmul1, hdiv_eq]
    have hpt_k : ∀ p : Path nX nA k, 0 < pathProb M p →
        (∑ r : Row nX nA, rowL2Sq (muAt M p r) (muStar M r)) ≤
          4 * (Fintype.card (Row nX nA) : ℝ) * Z k p +
          8 * (∑ r : Row nX nA, (zeroMass M (muAt M p) r) ^ 2) +
          2 * (Fintype.card (Row nX nA) : ℝ) *
            (if BadLocEvent M δ₂ k p then 1 else 0) := by
      intro p _
      by_cases hgood : StillGood M δ₂ (k / 4) p
      · have hnotbad : ¬ BadLocEvent M δ₂ k p := fun hb =>
          ((not_StillGood_iff_BadLoc M δ₂ k p).mpr hb) hgood
        simp only [hnotbad, ↓reduceIte, mul_zero, add_zero]
        have hZk : Z k p = LPos M (phiAt M p) := by dsimp only [Z]; exact if_pos hgood
        rw [hZk]
        have hrow : ∀ r : Row nX nA,
            rowL2Sq (muAt M p r) (muStar M r) ≤
              4 * LPos M (phiAt M p) + 8 * (zeroMass M (muAt M p) r) ^ 2 := by
          intro r
          have htri := rowL2Sq_softmax_muStar_le M (phiAt M p) r
          have hsym_l2 : rowL2Sq (posSoftmax M r (phiAt M p r)) (muStar M r) =
              rowL2Sq (muStar M r) (posSoftmax M r (phiAt M p r)) := by
            unfold rowL2Sq; refine Finset.sum_congr rfl (fun y _ => by ring)
          have hpinsk := pinsker_posKLRow M r (phiAt M p r)
          have hl2_le_l1 := rowL2Sq_le_rowL1_sq (muStar M r) (posSoftmax M r (phiAt M p r))
          have hkl_le_L : posKLRow M r (phiAt M p r) ≤ LPos M (phiAt M p) := by
            have hw1 := rowWeight_ge_one M r
            have hkl0 := posKLRow_nonneg M r (phiAt M p r)
            have h1 : posKLRow M r (phiAt M p r) ≤ rowWeight M r * posKLRow M r (phiAt M p r) := by
              nlinarith only [hw1, hkl0]
            have h2 : rowWeight M r * posKLRow M r (phiAt M p r) ≤ LPos M (phiAt M p) := by
              unfold LPos
              exact Finset.single_le_sum
                (fun r' _ => mul_nonneg (rowWeight_pos M r').le (posKLRow_nonneg M r' (phiAt M p r')))
                (Finset.mem_univ r)
            linarith only [h1, h2]
          unfold muAt softmaxRowwise at htri ⊢
          linarith only [htri, hsym_l2, hpinsk, hl2_le_l1, hkl_le_L]
        calc ∑ r : Row nX nA, rowL2Sq (muAt M p r) (muStar M r)
            ≤ ∑ r : Row nX nA, (4 * LPos M (phiAt M p) + 8 * (zeroMass M (muAt M p) r) ^ 2) :=
              Finset.sum_le_sum (fun r _ => hrow r)
          _ = 4 * (Fintype.card (Row nX nA) : ℝ) * LPos M (phiAt M p) +
                8 * ∑ r : Row nX nA, (zeroMass M (muAt M p) r) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← Finset.mul_sum]; ring
      · have hbad : BadLocEvent M δ₂ k p := (not_StillGood_iff_BadLoc M δ₂ k p).mp hgood
        simp only [hbad, ↓reduceIte, mul_one]
        have hsum_le : ∑ r : Row nX nA, rowL2Sq (muAt M p r) (muStar M r) ≤
            2 * (Fintype.card (Row nX nA) : ℝ) := by
          calc ∑ r : Row nX nA, rowL2Sq (muAt M p r) (muStar M r)
              ≤ ∑ _r : Row nX nA, (2 : ℝ) := Finset.sum_le_sum (fun r _ =>
                prob_diff_sq_sum_le_two (softmax_nonneg M.hnX (phiAt M p r))
                  (softmax_sum M.hnX (phiAt M p r)) (muStar_nonneg M r) (muStar_sum M r))
            _ = 2 * (Fintype.card (Row nX nA) : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        have hnn1 : 0 ≤ 4 * (Fintype.card (Row nX nA) : ℝ) * Z k p :=
          mul_nonneg (by positivity) (hZ_nonneg k p)
        have hnn2 : 0 ≤ 8 * ∑ r : Row nX nA, (zeroMass M (muAt M p) r) ^ 2 :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        linarith only [hsum_le, hnn1, hnn2]
    have hexp_k := expAt_mono M k hpt_k
    rw [expAt_add, expAt_add, expAt_const_mul, expAt_const_mul, expAt_const_mul] at hexp_k
    have hzm_k : expAt M k (fun p => ∑ r : Row nX nA, (zeroMass M (muAt M p) r) ^ 2) ≤
        C_z2 * upperRate M k := by
      by_cases hZ : HasZeroTarget M
      · have h1 := hK_z2 k hk_Kz2
        have hg_ge : (k : ℝ) ^ (-(2 * (1 - M.b))) ≤ upperRate M k := by
          unfold upperRate; simp only [hZ, ↓reduceIte]
          have h2' : 0 ≤ (if HasBackupVariance M then (k : ℝ) ^ (-M.b) else 0) := by
            split_ifs
            · exact Real.rpow_nonneg (Nat.cast_nonneg k) _
            · exact le_rfl
          linarith only [h2']
        exact le_trans h1 (mul_le_mul_of_nonneg_left hg_ge hC_z2.le)
      · have hzero : expAt M k (fun p => ∑ r : Row nX nA, (zeroMass M (muAt M p) r) ^ 2) = 0 := by
          unfold expAt
          refine Finset.sum_eq_zero (fun p _ => ?_)
          dsimp only
          have hsum0 : ∑ r : Row nX nA, (zeroMass M (muAt M p) r) ^ 2 = 0 :=
            Finset.sum_eq_zero (fun r _ => by rw [zeroMass_eq_zero_of_not_Z M hZ]; ring)
          rw [hsum0, mul_zero]
        rw [hzero]; positivity
    have hbad_k : probAt M k (BadLocEvent M δ₂ k) ≤ upperRate M k :=
      le_trans (by simpa using hK_loc k hk_loc) (inv_le_upperRate M hZV (by omega))
    have h1 := mul_le_mul_of_nonneg_left hzk_le (by positivity : 0 ≤ 4 * (Fintype.card (Row nX nA) : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hzm_k (by norm_num : (0 : ℝ) ≤ 8)
    have h3 := mul_le_mul_of_nonneg_left hbad_k (by positivity : 0 ≤ 2 * (Fintype.card (Row nX nA) : ℝ))
    have hprob_eq : expAt M k (fun p => if BadLocEvent M δ₂ k p then 1 else 0) =
        probAt M k (BadLocEvent M δ₂ k) := rfl
    rw [hprob_eq] at hexp_k
    change totalErr M k ≤ _ at hexp_k
    have hCeq : C_final * upperRate M k =
        4 * (Fintype.card (Row nX nA) : ℝ) *
          (((4 / pMin M) * totalWeight M + B_const / lam) * upperRate M k) +
        8 * (C_z2 * upperRate M k) +
        2 * (Fintype.card (Row nX nA) : ℝ) * upperRate M k := by
      dsimp only [C_final]; ring
    linarith only [hexp_k, h1, h2, h3, hCeq]

-- ============================================================================
-- Section 8: Backup-Variance Lower Bound (Proposition 5)
-- ============================================================================

lemma totalErr_le_two_card (M : TabularInstance nX nA) (k : ℕ) :
    totalErr M k ≤ 2 * (Fintype.card (Row nX nA) : ℝ) := by
  have hpt : ∀ p : Path nX nA k, 0 < pathProb M p →
      (∑ r : Row nX nA, rowL2Sq (muAt M p r) (muStar M r)) ≤
        2 * (Fintype.card (Row nX nA) : ℝ) := by
    intro p _
    calc ∑ r : Row nX nA, rowL2Sq (muAt M p r) (muStar M r)
        ≤ ∑ _r : Row nX nA, (2 : ℝ) := Finset.sum_le_sum (fun r _ =>
          prob_diff_sq_sum_le_two (softmax_nonneg M.hnX (phiAt M p r))
            (softmax_sum M.hnX (phiAt M p r)) (muStar_nonneg M r) (muStar_sum M r))
      _ = 2 * (Fintype.card (Row nX nA) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h := expAt_mono M k hpt
  rwa [expAt_const] at h

lemma totalErr_isBigO_pow_neg_b (M : TabularInstance nX nA)
    (hV : HasBackupVariance M) (hcase : ¬ HasZeroTarget M ∨ M.b ≤ 2 / 3) :
    IsBigO (totalErr M) (fun k => (k : ℝ) ^ (-M.b)) := by
  rcases universal_upper_bound M with ⟨C, hC, K, hK⟩
  refine ⟨2 * C, by positivity, max 1 K, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hbound := hK k (le_trans (le_max_right _ _) hk)
  have hup_le : upperRate M k ≤ 2 * (k : ℝ) ^ (-M.b) := by
    unfold upperRate
    classical
    rw [if_pos hV]
    rcases hcase with hnoZ | hble
    · rw [if_neg hnoZ, zero_add]
      have h0 : 0 ≤ (k : ℝ) ^ (-M.b) := Real.rpow_nonneg (Nat.cast_nonneg k) _
      linarith only [h0]
    · by_cases hZ : HasZeroTarget M
      · rw [if_pos hZ]
        have hexp : -(2 * (1 - M.b)) ≤ -M.b := by linarith
        have hr := Real.rpow_le_rpow_of_exponent_le hk1' hexp
        linarith only [hr]
      · rw [if_neg hZ, zero_add]
        have h0 : 0 ≤ (k : ℝ) ^ (-M.b) := Real.rpow_nonneg (Nat.cast_nonneg k) _
        linarith only [h0]
  have hmul := mul_le_mul_of_nonneg_left hup_le hC.le
  linarith only [hbound, hmul]

lemma totalErr_uniform_upper (M : TabularInstance nX nA)
    (hO : IsBigO (totalErr M) (fun k => (k : ℝ) ^ (-M.b))) :
    ∃ C_up : ℝ, 0 < C_up ∧ ∀ j : ℕ, totalErr M j ≤ C_up * ((j + 1 : ℝ) ^ (-M.b)) := by
  rcases hO with ⟨C, hC, K, hK⟩
  have hb0 : 0 < M.b := by linarith [M.hb_gt]
  set K₁ := max 1 K
  have h2b : 0 < (2 : ℝ) ^ M.b := Real.rpow_pos_of_pos (by norm_num) M.b
  set C_up := max (C * (2 : ℝ) ^ M.b)
    (2 * (Fintype.card (Row nX nA) : ℝ) * ((K₁ + 1 : ℝ) ^ M.b))
  have hC_up : 0 < C_up := lt_of_lt_of_le (mul_pos hC h2b) (le_max_left _ _)
  refine ⟨C_up, hC_up, fun j => ?_⟩
  have hj1_pos : (0 : ℝ) < (j + 1 : ℝ) := by positivity
  by_cases hj : K₁ ≤ j
  · have hj1 : 1 ≤ j := le_trans (le_max_left _ _) hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    have hK_j := hK j (le_trans (le_max_right _ _) hj)
    have hle2 : (j + 1 : ℝ) ≤ 2 * (j : ℝ) := by
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      linarith only [this]
    have hpow : (j : ℝ) ^ (-M.b) ≤ (2 : ℝ) ^ M.b * (j + 1 : ℝ) ^ (-M.b) := by
      have h1 : (j + 1 : ℝ) ^ M.b ≤ (2 * (j : ℝ)) ^ M.b :=
        Real.rpow_le_rpow hj1_pos.le hle2 hb0.le
      rw [Real.mul_rpow (by norm_num) hj_pos.le] at h1
      rw [Real.rpow_neg hj_pos.le, Real.rpow_neg hj1_pos.le]
      have hp1 : 0 < (j + 1 : ℝ) ^ M.b := Real.rpow_pos_of_pos hj1_pos M.b
      have hp2 : 0 < (j : ℝ) ^ M.b := Real.rpow_pos_of_pos hj_pos M.b
      have hinv := inv_anti₀ hp1 h1
      rw [mul_inv] at hinv
      have hmul := mul_le_mul_of_nonneg_left hinv h2b.le
      have hcancel : (2 : ℝ) ^ M.b * (((2 : ℝ) ^ M.b)⁻¹ * ((j : ℝ) ^ M.b)⁻¹) = ((j : ℝ) ^ M.b)⁻¹ := by
        field_simp [h2b.ne', hp2.ne']
      linarith only [hmul, hcancel]
    have hC_le : C * (2 : ℝ) ^ M.b ≤ C_up := le_max_left _ _
    have h1 := mul_le_mul_of_nonneg_left hpow hC.le
    have h2 := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hj1_pos.le (-M.b))
    linarith only [hK_j, h1, h2]
  · have hj_lt : j < K₁ := not_le.mp hj
    have hle_K : (j + 1 : ℝ) ≤ (K₁ + 1 : ℝ) := by
      have : (j : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hj_lt.le
      linarith only [this]
    have hK_pos : (0 : ℝ) < (K₁ + 1 : ℝ) := by positivity
    have hpow_le : (K₁ + 1 : ℝ) ^ (-M.b) ≤ (j + 1 : ℝ) ^ (-M.b) := by
      rw [Real.rpow_neg hK_pos.le, Real.rpow_neg hj1_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hj1_pos M.b)
        (Real.rpow_le_rpow hj1_pos.le hle_K hb0.le)
    have hcancel : 2 * (Fintype.card (Row nX nA) : ℝ) =
        (2 * (Fintype.card (Row nX nA) : ℝ) * ((K₁ + 1 : ℝ) ^ M.b)) * (K₁ + 1 : ℝ) ^ (-M.b) := by
      rw [Real.rpow_neg hK_pos.le]
      have hp : (K₁ + 1 : ℝ) ^ M.b ≠ 0 := (Real.rpow_pos_of_pos hK_pos M.b).ne'
      field_simp [hp]
    have hC_le : 2 * (Fintype.card (Row nX nA) : ℝ) * ((K₁ + 1 : ℝ) ^ M.b) ≤ C_up := le_max_right _ _
    have h1 := mul_le_mul_of_nonneg_left hpow_le
      (by have := Real.rpow_nonneg hK_pos.le M.b; positivity :
        0 ≤ 2 * (Fintype.card (Row nX nA) : ℝ) * ((K₁ + 1 : ℝ) ^ M.b))
    have h2 := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hj1_pos.le (-M.b))
    linarith only [totalErr_le_two_card M j, hcancel, h1, h2]

lemma exists_pos_support_dir (M : TabularInstance nX nA) (hV : HasBackupVariance M) :
    ∃ (r₀ : Row nX nA) (v : Fin nX → ℝ),
      (∀ z : Fin nX, z ∉ suppSet M r₀ → v z = 0) ∧
      (∑ y ∈ suppSet M r₀, v y = 0) ∧
      (∑ y : Fin nX, (v y) ^ 2 = 1) ∧
      0 < backupVar M (muStar M) r₀ v := by
  rcases hV with ⟨r₀, w, hw_ne⟩
  have hm_pos : (0 : ℝ) < (suppCard M r₀ : ℝ) := Nat.cast_pos.mpr (suppCard_pos M r₀)
  let c₀ : ℝ := (∑ y ∈ suppSet M r₀, w y) / (suppCard M r₀ : ℝ)
  let u : Fin nX → ℝ := fun y => if y ∈ suppSet M r₀ then w y - c₀ else 0
  have hu_supp : ∀ z : Fin nX, z ∉ suppSet M r₀ → u z = 0 := fun z hz => by
    dsimp only [u]; exact if_neg hz
  have hu_sum : ∑ y ∈ suppSet M r₀, u y = 0 := by
    have h1 : ∑ y ∈ suppSet M r₀, u y = ∑ y ∈ suppSet M r₀, (w y - c₀) :=
      Finset.sum_congr rfl (fun y hy => by dsimp only [u]; exact if_pos hy)
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    change (∑ y ∈ suppSet M r₀, w y) - (suppCard M r₀ : ℝ) * c₀ = 0
    dsimp only [c₀]
    field_simp [hm_pos.ne']; ring
  have hbell_eq : ∀ y : Fin nX, bellmanOp M (muStar M) r₀ y = muStar M r₀ y := fun y =>
    congrFun (congrFun (muStar_bellman M) r₀) y
  have hmean_u : ∑ y : Fin nX, bellmanOp M (muStar M) r₀ y * u y =
      (∑ y : Fin nX, bellmanOp M (muStar M) r₀ y * w y) - c₀ := by
    simp_rw [hbell_eq]
    rw [← sum_suppSet_add_zeroSet M r₀ (fun y => muStar M r₀ y * u y),
      ← sum_suppSet_add_zeroSet M r₀ (fun y => muStar M r₀ y * w y)]
    have hz1 : ∑ z ∈ zeroSet M r₀, muStar M r₀ z * u z = 0 :=
      Finset.sum_eq_zero (fun z hz => by rw [(mem_zeroSet_iff M r₀ z).mp hz, zero_mul])
    have hz2 : ∑ z ∈ zeroSet M r₀, muStar M r₀ z * w z = 0 :=
      Finset.sum_eq_zero (fun z hz => by rw [(mem_zeroSet_iff M r₀ z).mp hz, zero_mul])
    have hs : ∑ y ∈ suppSet M r₀, muStar M r₀ y * u y =
        (∑ y ∈ suppSet M r₀, muStar M r₀ y * w y) - c₀ := by
      have h1 : ∑ y ∈ suppSet M r₀, muStar M r₀ y * u y =
          ∑ y ∈ suppSet M r₀, (muStar M r₀ y * w y - muStar M r₀ y * c₀) :=
        Finset.sum_congr rfl (fun y hy => by dsimp only [u]; rw [if_pos hy]; ring)
      rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_suppSet_muStar M r₀, one_mul]
    linarith only [hz1, hz2, hs]
  have hvar_eq : backupVar M (muStar M) r₀ u = backupVar M (muStar M) r₀ w := by
    unfold backupVar
    refine Finset.sum_congr rfl (fun o _ => ?_)
    rcases eq_or_lt_of_le (Q_nonneg M r₀ o.1) with hQ0 | hQpos
    · rw [← hQ0]; simp
    · rcases eq_or_lt_of_le (muStar_nonneg M o.1 o.2) with hm0 | hmpos
      · rw [← hm0]; simp
      · have hx1_mem : o.1.1 ∈ suppSet M r₀ := by
          rw [mem_suppSet_iff]
          by_contra hnot
          have h0 : muStar M r₀ o.1.1 = 0 := le_antisymm (not_lt.mp hnot) (muStar_nonneg M r₀ o.1.1)
          have hP0 := P_eq_zero_of_muStar_eq_zero M h0
          unfold Q at hQpos
          rw [hP0, zero_mul] at hQpos
          exact lt_irrefl 0 hQpos
        have ho2_mem : o.2 ∈ suppSet M r₀ :=
          support_mono M hQpos ((mem_suppSet_iff M o.1 o.2).mpr hmpos)
        have hu1 : u o.1.1 = w o.1.1 - c₀ := by dsimp only [u]; exact if_pos hx1_mem
        have hu2 : u o.2 = w o.2 - c₀ := by dsimp only [u]; exact if_pos ho2_mem
        rw [hu1, hu2, hmean_u]
        congr 1; ring
  have hvar_u_pos : 0 < backupVar M (muStar M) r₀ u := by
    have hnn : 0 ≤ backupVar M (muStar M) r₀ u := by
      unfold backupVar
      exact Finset.sum_nonneg (fun o _ =>
        mul_nonneg (mul_nonneg (Q_nonneg M r₀ o.1) (muStar_nonneg M o.1 o.2)) (sq_nonneg _))
    exact lt_of_le_of_ne hnn (by rw [hvar_eq]; exact Ne.symm hw_ne)
  set Su := ∑ y : Fin nX, (u y) ^ 2
  have hSu_pos : 0 < Su := by
    have hnn : 0 ≤ Su := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    refine lt_of_le_of_ne hnn (fun h0 => ?_)
    have hu0 : ∀ y : Fin nX, u y = 0 := fun y => by
      have hle : (u y) ^ 2 ≤ Su := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
      exact pow_eq_zero (le_antisymm (by linarith only [hle, h0]) (sq_nonneg _))
    have hbv0 : backupVar M (muStar M) r₀ u = 0 := by
      unfold backupVar
      refine Finset.sum_eq_zero (fun o _ => ?_)
      simp [hu0]
    linarith only [hvar_u_pos, hbv0]
  set s := Real.sqrt Su
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hSu_pos
  refine ⟨r₀, fun y => u y / s, ?_, ?_, ?_, ?_⟩
  · intro z hz; dsimp only; rw [hu_supp z hz, zero_div]
  · simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, hu_sum, zero_mul]
  · simp_rw [div_pow, div_eq_mul_inv]; rw [← Finset.sum_mul, Real.sq_sqrt hSu_pos.le]
    exact mul_inv_cancel₀ hSu_pos.ne'
  · have hscale : backupVar M (muStar M) r₀ (fun y => u y / s) =
        backupVar M (muStar M) r₀ u / Su := by
      unfold backupVar
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun o _ => ?_)
      have hsum_div : ∑ y : Fin nX, bellmanOp M (muStar M) r₀ y * (u y / s) =
          (∑ y : Fin nX, bellmanOp M (muStar M) r₀ y * u y) / s := by
        simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
      rw [hsum_div]
      have hsq : ((1 - M.γ) * (u o.1.1 / s) + M.γ * (u o.2 / s) -
          (∑ y : Fin nX, bellmanOp M (muStar M) r₀ y * u y) / s) ^ 2 =
          ((1 - M.γ) * u o.1.1 + M.γ * u o.2 -
            ∑ y : Fin nX, bellmanOp M (muStar M) r₀ y * u y) ^ 2 * Su⁻¹ := by
        have h1 : (1 - M.γ) * (u o.1.1 / s) + M.γ * (u o.2 / s) -
            (∑ y : Fin nX, bellmanOp M (muStar M) r₀ y * u y) / s =
            ((1 - M.γ) * u o.1.1 + M.γ * u o.2 -
              ∑ y : Fin nX, bellmanOp M (muStar M) r₀ y * u y) / s := by ring
        rw [h1, div_pow, Real.sq_sqrt hSu_pos.le, div_eq_mul_inv]
      rw [hsq]; ring
    rw [hscale]
    exact div_pos hvar_u_pos hSu_pos

lemma backupVar_ge_on_loc (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    (hv1 : ∑ y : Fin nX, (v y) ^ 2 = 1) (μ : DistMat nX nA)
    (hμ0 : ∀ r y, 0 ≤ μ r y) (hμ1 : ∀ r, ∑ y, μ r y = 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hloc : ∀ r, rowL1 (μ r) (muStar M r) ≤ δ) :
    backupVar M (muStar M) r₀ v - 8 * δ ≤ backupVar M μ r₀ v := by
  have hv_abs : ∀ y : Fin nX, |v y| ≤ 1 := fun y => by
    have hle : (v y) ^ 2 ≤ 1 := by
      rw [← hv1]
      exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
    have hsq : |v y| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs, one_pow]; exact hle
    nlinarith [abs_nonneg (v y)]
  have hprob_dot : ∀ p : Fin nX → ℝ, (∀ y, 0 ≤ p y) → (∑ y, p y = 1) →
      |∑ y : Fin nX, p y * v y| ≤ 1 := fun p hp0 hp1 => by
    calc |∑ y : Fin nX, p y * v y|
        ≤ ∑ y : Fin nX, |p y * v y| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : Fin nX, p y * |v y| := Finset.sum_congr rfl (fun y _ => by rw [abs_mul, abs_of_nonneg (hp0 y)])
      _ ≤ ∑ y : Fin nX, p y * 1 := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hv_abs y) (hp0 y))
      _ = 1 := by simp [hp1]
  set m1 := ∑ y : Fin nX, bellmanOp M μ r₀ y * v y
  set m2 := ∑ y : Fin nX, bellmanOp M (muStar M) r₀ y * v y
  have hm1_abs : |m1| ≤ 1 := hprob_dot _ (bellmanOp_nonneg M hμ0 r₀) (bellmanOp_sum M hμ1 r₀)
  have hm2_abs : |m2| ≤ 1 :=
    hprob_dot _ (bellmanOp_nonneg M (muStar_nonneg M) r₀) (bellmanOp_sum M (muStar_sum M) r₀)
  have hm_diff : |m1 - m2| ≤ δ := by
    have hrew : m1 - m2 =
        M.γ * ∑ r' : Row nX nA, Q M r₀ r' * ∑ y : Fin nX, (μ r' y - muStar M r' y) * v y := by
      dsimp only [m1, m2]
      rw [← Finset.sum_sub_distrib]
      have hsub : ∀ y : Fin nX, bellmanOp M μ r₀ y * v y - bellmanOp M (muStar M) r₀ y * v y =
          M.γ * ∑ r' : Row nX nA, Q M r₀ r' * ((μ r' y - muStar M r' y) * v y) := by
        intro y
        unfold bellmanOp
        have h1 : (∑ r', Q M r₀ r' * μ r' y - ∑ r', Q M r₀ r' * muStar M r' y) * v y =
            ∑ r', Q M r₀ r' * ((μ r' y - muStar M r' y) * v y) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun r' _ => by ring)
        calc ((1 - M.γ) * M.P r₀ y + M.γ * ∑ r', Q M r₀ r' * μ r' y) * v y -
              ((1 - M.γ) * M.P r₀ y + M.γ * ∑ r', Q M r₀ r' * muStar M r' y) * v y
            = M.γ * ((∑ r', Q M r₀ r' * μ r' y - ∑ r', Q M r₀ r' * muStar M r' y) * v y) := by ring
          _ = _ := by rw [h1]
      simp_rw [hsub, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun r' _ => (Finset.mul_sum _ _ _).symm)
    rw [hrew, abs_mul, abs_of_pos M.hγ_pos]
    calc M.γ * |∑ r' : Row nX nA, Q M r₀ r' * ∑ y : Fin nX, (μ r' y - muStar M r' y) * v y|
        ≤ 1 * (∑ r' : Row nX nA, |Q M r₀ r' * ∑ y : Fin nX, (μ r' y - muStar M r' y) * v y|) :=
          mul_le_mul M.hγ_lt.le (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (by norm_num)
      _ = ∑ r' : Row nX nA, Q M r₀ r' * |∑ y : Fin nX, (μ r' y - muStar M r' y) * v y| := by
          rw [one_mul]
          exact Finset.sum_congr rfl (fun r' _ => by rw [abs_mul, abs_of_nonneg (Q_nonneg M r₀ r')])
      _ ≤ ∑ r' : Row nX nA, Q M r₀ r' * δ := by
          refine Finset.sum_le_sum (fun r' _ => mul_le_mul_of_nonneg_left ?_ (Q_nonneg M r₀ r'))
          calc |∑ y : Fin nX, (μ r' y - muStar M r' y) * v y|
              ≤ ∑ y : Fin nX, |(μ r' y - muStar M r' y) * v y| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ y : Fin nX, |μ r' y - muStar M r' y| * 1 := Finset.sum_le_sum (fun y _ => by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_abs y) (abs_nonneg _))
            _ = rowL1 (μ r') (muStar M r') := by unfold rowL1; simp
            _ ≤ δ := hloc r'
      _ = δ := by rw [← Finset.sum_mul, Q_sum M r₀, one_mul]
  let f1 : RowOutcome nX nA → ℝ := fun o => ((1 - M.γ) * v o.1.1 + M.γ * v o.2 - m1) ^ 2
  let f2 : RowOutcome nX nA → ℝ := fun o => ((1 - M.γ) * v o.1.1 + M.γ * v o.2 - m2) ^ 2
  have hf_bounds : ∀ o : RowOutcome nX nA, 0 ≤ f1 o ∧ f1 o ≤ 4 ∧ |f1 o - f2 o| ≤ 4 * δ := by
    intro o
    set a := (1 - M.γ) * v o.1.1 + M.γ * v o.2
    have ha_abs : |a| ≤ 1 := by
      calc |a| ≤ |(1 - M.γ) * v o.1.1| + |M.γ * v o.2| := abs_add_le _ _
        _ = (1 - M.γ) * |v o.1.1| + M.γ * |v o.2| := by
            rw [abs_mul, abs_mul, abs_of_pos (by linarith [M.hγ_lt]), abs_of_pos M.hγ_pos]
        _ ≤ (1 - M.γ) * 1 + M.γ * 1 := by
            have h1 := mul_le_mul_of_nonneg_left (hv_abs o.1.1) (by linarith [M.hγ_lt] : 0 ≤ 1 - M.γ)
            have h2 := mul_le_mul_of_nonneg_left (hv_abs o.2) M.hγ_pos.le
            linarith only [h1, h2]
        _ = 1 := by ring
    have hf1_le : f1 o ≤ 4 := by
      have hle2 : |a - m1| ≤ 2 := by
        calc |a - m1| ≤ |a| + |m1| := abs_sub _ _
          _ ≤ 2 := by linarith only [ha_abs, hm1_abs]
      have hsq : |a - m1| ^ 2 ≤ 2 ^ 2 := sq_le_sq' (by linarith only [abs_nonneg (a - m1), hle2]) hle2
      rw [sq_abs] at hsq
      dsimp only [f1]; linarith only [hsq]
    have hdiff_le : |f1 o - f2 o| ≤ 4 * δ := by
      have hfac : f1 o - f2 o = (m2 - m1) * (2 * a - m1 - m2) := by dsimp only [f1, f2]; ring
      rw [hfac, abs_mul]
      have h1 : |m2 - m1| ≤ δ := by rw [abs_sub_comm]; exact hm_diff
      have h2 : |2 * a - m1 - m2| ≤ 4 := by
        calc |2 * a - m1 - m2| ≤ |2 * a - m1| + |m2| := abs_sub _ _
          _ ≤ |2 * a| + |m1| + |m2| := by linarith only [abs_sub (2 * a) m1]
          _ = 2 * |a| + |m1| + |m2| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 4 := by linarith only [ha_abs, hm1_abs, hm2_abs]
      calc |m2 - m1| * |2 * a - m1 - m2| ≤ δ * 4 :=
            mul_le_mul h1 h2 (abs_nonneg _) hδ0
        _ = 4 * δ := by ring
    exact ⟨sq_nonneg _, hf1_le, hdiff_le⟩
  have hdiff_var : |backupVar M μ r₀ v - backupVar M (muStar M) r₀ v| ≤ 8 * δ := by
    have hrew : backupVar M μ r₀ v - backupVar M (muStar M) r₀ v =
        ∑ o : RowOutcome nX nA, Q M r₀ o.1 *
          ((μ o.1 o.2 - muStar M o.1 o.2) * f1 o + muStar M o.1 o.2 * (f1 o - f2 o)) := by
      unfold backupVar
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun o _ => ?_)
      dsimp only [f1, f2, m1, m2]; ring
    rw [hrew]
    calc |∑ o : RowOutcome nX nA, Q M r₀ o.1 *
            ((μ o.1 o.2 - muStar M o.1 o.2) * f1 o + muStar M o.1 o.2 * (f1 o - f2 o))|
        ≤ ∑ o : RowOutcome nX nA, |Q M r₀ o.1 *
            ((μ o.1 o.2 - muStar M o.1 o.2) * f1 o + muStar M o.1 o.2 * (f1 o - f2 o))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ o : RowOutcome nX nA, Q M r₀ o.1 *
            (4 * |μ o.1 o.2 - muStar M o.1 o.2| + 4 * δ * muStar M o.1 o.2) := by
          refine Finset.sum_le_sum (fun o _ => ?_)
          rw [abs_mul, abs_of_nonneg (Q_nonneg M r₀ o.1)]
          refine mul_le_mul_of_nonneg_left ?_ (Q_nonneg M r₀ o.1)
          rcases hf_bounds o with ⟨hf1_0, hf1_4, hfd⟩
          calc |(μ o.1 o.2 - muStar M o.1 o.2) * f1 o + muStar M o.1 o.2 * (f1 o - f2 o)|
              ≤ |(μ o.1 o.2 - muStar M o.1 o.2) * f1 o| + |muStar M o.1 o.2 * (f1 o - f2 o)| :=
                abs_add_le _ _
            _ = |μ o.1 o.2 - muStar M o.1 o.2| * f1 o + muStar M o.1 o.2 * |f1 o - f2 o| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hf1_0, abs_of_nonneg (muStar_nonneg M o.1 o.2)]
            _ ≤ |μ o.1 o.2 - muStar M o.1 o.2| * 4 + muStar M o.1 o.2 * (4 * δ) := by
                have h1 := mul_le_mul_of_nonneg_left hf1_4 (abs_nonneg (μ o.1 o.2 - muStar M o.1 o.2))
                have h2 := mul_le_mul_of_nonneg_left hfd (muStar_nonneg M o.1 o.2)
                linarith only [h1, h2]
            _ = 4 * |μ o.1 o.2 - muStar M o.1 o.2| + 4 * δ * muStar M o.1 o.2 := by ring
      _ = 4 * (∑ r' : Row nX nA, Q M r₀ r' * rowL1 (μ r') (muStar M r')) +
          4 * δ * (∑ r' : Row nX nA, Q M r₀ r' * ∑ y : Fin nX, muStar M r' y) := by
          rw [Fintype.sum_prod_type]
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun r' _ => ?_)
            unfold rowL1
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => by ring)
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun r' _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => by ring)
      _ ≤ 4 * δ + 4 * δ := by
          simp_rw [muStar_sum M, mul_one, Q_sum M r₀, mul_one]
          have h1 : ∑ r' : Row nX nA, Q M r₀ r' * rowL1 (μ r') (muStar M r') ≤ δ := by
            calc ∑ r' : Row nX nA, Q M r₀ r' * rowL1 (μ r') (muStar M r')
                ≤ ∑ r' : Row nX nA, Q M r₀ r' * δ :=
                  Finset.sum_le_sum (fun r' _ => mul_le_mul_of_nonneg_left (hloc r') (Q_nonneg M r₀ r'))
              _ = δ := by rw [← Finset.sum_mul, Q_sum M r₀, one_mul]
          linarith only [h1]
      _ = 8 * δ := by ring
  linarith only [(abs_le.mp hdiff_var).1]

def psiVal (r₀ : Row nX nA) (v : Fin nX → ℝ) (φ : Logits nX nA) : ℝ :=
  ∑ y : Fin nX, v y * φ r₀ y

def psiStar (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ) : ℝ :=
  ∑ y ∈ suppSet M r₀, v y * Real.log (muStar M r₀ y)

def psiDrift (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ) (φ : Logits nX nA) : ℝ :=
  ∑ y : Fin nX, v y * (bellmanOp M (softmaxRowwise φ) r₀ y - softmax (φ r₀) y)

def psiNoise (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    (φ : Logits nX nA) (ω : StepOutcome nX nA) : ℝ :=
  ∑ y : Fin nX, v y *
    ((1 - M.γ) * indicator (ω r₀).1.1 y + M.γ * indicator (ω r₀).2 y -
      bellmanOp M (softmaxRowwise φ) r₀ y)

def driftSum (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    (m : ℕ) : ∀ {n : ℕ}, m ≤ n → Path nX nA n → ℝ
  | 0, _, _ => 0
  | n + 1, hmn, p =>
      if h : m = n + 1 then 0
      else driftSum M r₀ v m (Nat.lt_succ_iff.mp (lt_of_le_of_ne hmn h)) p.1 +
        stepSize M n * psiDrift M r₀ v (phiAt M p.1)

def driftSqSum (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    (m : ℕ) : ∀ {n : ℕ}, m ≤ n → Path nX nA n → ℝ
  | 0, _, _ => 0
  | n + 1, hmn, p =>
      if h : m = n + 1 then 0
      else driftSqSum M r₀ v m (Nat.lt_succ_iff.mp (lt_of_le_of_ne hmn h)) p.1 +
        stepSize M n * (psiDrift M r₀ v (phiAt M p.1)) ^ 2

def noiseSum (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    (m : ℕ) : ∀ {n : ℕ}, m ≤ n → Path nX nA n → ℝ
  | 0, _, _ => 0
  | n + 1, hmn, p =>
      if h : m = n + 1 then 0
      else noiseSum M r₀ v m (Nat.lt_succ_iff.mp (lt_of_le_of_ne hmn h)) p.1 +
        stepSize M n * psiNoise M r₀ v (phiAt M p.1) p.2

lemma driftSum_self (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    (m : ℕ) (p : Path nX nA m) : driftSum M r₀ v m le_rfl p = 0 := by
  cases m <;> simp [driftSum]

lemma driftSum_step (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    {m n : ℕ} (hmn : m ≤ n) (h : Path nX nA n) (ω : StepOutcome nX nA) :
    driftSum M r₀ v m (Nat.le_succ_of_le hmn) (h, ω) =
      driftSum M r₀ v m hmn h + stepSize M n * psiDrift M r₀ v (phiAt M h) := by
  have hne : m ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hmn)
  simp [driftSum, hne]

lemma driftSqSum_self (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    (m : ℕ) (p : Path nX nA m) : driftSqSum M r₀ v m le_rfl p = 0 := by
  cases m <;> simp [driftSqSum]

lemma driftSqSum_step (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    {m n : ℕ} (hmn : m ≤ n) (h : Path nX nA n) (ω : StepOutcome nX nA) :
    driftSqSum M r₀ v m (Nat.le_succ_of_le hmn) (h, ω) =
      driftSqSum M r₀ v m hmn h + stepSize M n * (psiDrift M r₀ v (phiAt M h)) ^ 2 := by
  have hne : m ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hmn)
  simp [driftSqSum, hne]

lemma noiseSum_self (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    (m : ℕ) (p : Path nX nA m) : noiseSum M r₀ v m le_rfl p = 0 := by
  cases m <;> simp [noiseSum]

lemma noiseSum_step (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    {m n : ℕ} (hmn : m ≤ n) (h : Path nX nA n) (ω : StepOutcome nX nA) :
    noiseSum M r₀ v m (Nat.le_succ_of_le hmn) (h, ω) =
      noiseSum M r₀ v m hmn h + stepSize M n * psiNoise M r₀ v (phiAt M h) ω := by
  have hne : m ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hmn)
  simp [noiseSum, hne]

lemma psiVal_step_sub (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    (j : ℕ) (φ : Logits nX nA) (ω : StepOutcome nX nA) :
    psiVal r₀ v (stepUpdate M j φ ω) - psiVal r₀ v φ =
      stepSize M j * psiDrift M r₀ v φ + stepSize M j * psiNoise M r₀ v φ ω := by
  unfold psiVal psiDrift psiNoise stepUpdate
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => by ring)

lemma psiNoise_eq_row (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    (φ : Logits nX nA) (ω : StepOutcome nX nA) :
    psiNoise M r₀ v φ ω =
      (1 - M.γ) * v (ω r₀).1.1 + M.γ * v (ω r₀).2 -
        ∑ y : Fin nX, bellmanOp M (softmaxRowwise φ) r₀ y * v y := by
  unfold psiNoise
  have h1 : ∀ y : Fin nX, v y * ((1 - M.γ) * indicator (ω r₀).1.1 y + M.γ * indicator (ω r₀).2 y -
      bellmanOp M (softmaxRowwise φ) r₀ y) =
      (1 - M.γ) * (indicator (ω r₀).1.1 y * v y) + M.γ * (indicator (ω r₀).2 y * v y) -
        bellmanOp M (softmaxRowwise φ) r₀ y * v y := fun y => by ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [indicator]

lemma condExp_psiNoise (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    (φ : Logits nX nA) : condExp M φ (psiNoise M r₀ v φ) = 0 := by
  unfold psiNoise
  rw [condExp_sum]
  refine Finset.sum_eq_zero (fun y _ => ?_)
  rw [condExp_const_mul, condExp_sub, condExp_row_backup, condExp_const, sub_self, mul_zero]

lemma condExp_psiNoise_sq (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    (φ : Logits nX nA) :
    condExp M φ (fun ω => (psiNoise M r₀ v φ ω) ^ 2) = backupVar M (softmaxRowwise φ) r₀ v := by
  have hfun : (fun ω => (psiNoise M r₀ v φ ω) ^ 2) =
      fun ω => (fun o : RowOutcome nX nA =>
        ((1 - M.γ) * v o.1.1 + M.γ * v o.2 -
          ∑ y : Fin nX, bellmanOp M (softmaxRowwise φ) r₀ y * v y) ^ 2) (ω r₀) := by
    funext ω; dsimp only; rw [psiNoise_eq_row]
  rw [hfun, condExp_row_marginal M φ r₀ (fun o : RowOutcome nX nA =>
    ((1 - M.γ) * v o.1.1 + M.γ * v o.2 -
      ∑ y : Fin nX, bellmanOp M (softmaxRowwise φ) r₀ y * v y) ^ 2)]
  rfl

lemma psiDrift_sq_le (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    (hv1 : ∑ y : Fin nX, (v y) ^ 2 = 1) (φ : Logits nX nA) :
    (psiDrift M r₀ v φ) ^ 2 ≤ 4 * ∑ r : Row nX nA, rowL2Sq (softmax (φ r)) (muStar M r) := by
  have hrew : psiDrift M r₀ v φ =
      M.γ * (∑ r' : Row nX nA, Q M r₀ r' * ∑ y : Fin nX, v y * (softmax (φ r') y - muStar M r' y)) -
      ∑ y : Fin nX, v y * (softmax (φ r₀) y - muStar M r₀ y) := by
    unfold psiDrift
    have hbell : ∀ y : Fin nX, bellmanOp M (softmaxRowwise φ) r₀ y - softmax (φ r₀) y =
        M.γ * (∑ r' : Row nX nA, Q M r₀ r' * (softmax (φ r') y - muStar M r' y)) -
          (softmax (φ r₀) y - muStar M r₀ y) := by
      intro y
      have hs := congrFun (congrFun (muStar_bellman M) r₀) y
      unfold bellmanOp at hs ⊢
      unfold softmaxRowwise
      have hd : ∑ r' : Row nX nA, Q M r₀ r' * (softmax (φ r') y - muStar M r' y) =
          (∑ r' : Row nX nA, Q M r₀ r' * softmax (φ r') y) -
            ∑ r' : Row nX nA, Q M r₀ r' * muStar M r' y := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun r' _ => by ring)
      rw [hd]; linarith only [hs]
    have houter : ∑ y : Fin nX, v y * (bellmanOp M (softmaxRowwise φ) r₀ y - softmax (φ r₀) y) =
        (∑ y : Fin nX, v y * (M.γ * ∑ r', Q M r₀ r' * (softmax (φ r') y - muStar M r' y))) -
          ∑ y : Fin nX, v y * (softmax (φ r₀) y - muStar M r₀ y) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun y _ => by rw [hbell y]; ring)
    rw [houter]
    congr 1
    have h1 : ∀ y : Fin nX, v y * (M.γ * ∑ r', Q M r₀ r' * (softmax (φ r') y - muStar M r' y)) =
        M.γ * ∑ r', Q M r₀ r' * (v y * (softmax (φ r') y - muStar M r' y)) := fun y => by
      have hp : v y * ∑ r', Q M r₀ r' * (softmax (φ r') y - muStar M r' y) =
          ∑ r', Q M r₀ r' * (v y * (softmax (φ r') y - muStar M r' y)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r' _ => by ring)
      rw [← hp]; ring
    rw [Finset.sum_congr rfl (fun y _ => h1 y), ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun r' _ => (Finset.mul_sum _ _ _).symm)
  have hcs_row : ∀ r : Row nX nA,
      (∑ y : Fin nX, v y * (softmax (φ r) y - muStar M r y)) ^ 2 ≤
        rowL2Sq (softmax (φ r)) (muStar M r) := fun r => by
    have h := cauchy_schwarz_finset Finset.univ v (fun y => softmax (φ r) y - muStar M r y)
    rw [hv1, one_mul] at h
    exact h
  have hpart1 : (M.γ * ∑ r' : Row nX nA, Q M r₀ r' * ∑ y : Fin nX, v y * (softmax (φ r') y - muStar M r' y)) ^ 2 ≤
      ∑ r : Row nX nA, rowL2Sq (softmax (φ r)) (muStar M r) := by
    rw [mul_pow]
    have hγ2 : M.γ ^ 2 ≤ 1 := by nlinarith [M.hγ_pos, M.hγ_lt]
    have hwcs := weighted_cauchy_schwarz_finset Finset.univ (Q M r₀)
      (fun r' => ∑ y : Fin nX, v y * (softmax (φ r') y - muStar M r' y))
      (fun r' _ => Q_nonneg M r₀ r')
    rw [Q_sum M r₀, one_mul] at hwcs
    have hsum_le : ∑ r' : Row nX nA, Q M r₀ r' *
        (∑ y : Fin nX, v y * (softmax (φ r') y - muStar M r' y)) ^ 2 ≤
        ∑ r' : Row nX nA, rowL2Sq (softmax (φ r')) (muStar M r') := by
      refine Finset.sum_le_sum (fun r' _ => ?_)
      have h1 := mul_le_mul_of_nonneg_left (hcs_row r') (Q_nonneg M r₀ r')
      have h2 : Q M r₀ r' * rowL2Sq (softmax (φ r')) (muStar M r') ≤
          rowL2Sq (softmax (φ r')) (muStar M r') := by
        have hnn : 0 ≤ rowL2Sq (softmax (φ r')) (muStar M r') :=
          Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        have h := mul_le_mul_of_nonneg_right (Q_le_one M r₀ r') hnn
        rwa [one_mul] at h
      linarith only [h1, h2]
    have hnn : 0 ≤ ∑ r' : Row nX nA, rowL2Sq (softmax (φ r')) (muStar M r') :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    nlinarith only [hγ2, hwcs, hsum_le, hnn, sq_nonneg (∑ r', Q M r₀ r' * ∑ y, v y * (softmax (φ r') y - muStar M r' y))]
  have hpart2 : (∑ y : Fin nX, v y * (softmax (φ r₀) y - muStar M r₀ y)) ^ 2 ≤
      ∑ r : Row nX nA, rowL2Sq (softmax (φ r)) (muStar M r) :=
    le_trans (hcs_row r₀)
      (Finset.single_le_sum (f := fun r => rowL2Sq (softmax (φ r)) (muStar M r))
        (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ r₀))
  rw [hrew]
  set A := M.γ * ∑ r' : Row nX nA, Q M r₀ r' * ∑ y : Fin nX, v y * (softmax (φ r') y - muStar M r' y)
  set B := ∑ y : Fin nX, v y * (softmax (φ r₀) y - muStar M r₀ y)
  have hsq : (A - B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A + B)]
  linarith only [hsq, hpart1, hpart2]

lemma psiVal_sub_psiStar_sq_on_loc (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    (hv_supp : ∀ z : Fin nX, z ∉ suppSet M r₀ → v z = 0)
    (hv_sum : ∑ y ∈ suppSet M r₀, v y = 0)
    (hv1 : ∑ y : Fin nX, (v y) ^ 2 = 1)
    (φ : Logits nX nA) (hloc : rowL1 (softmax (φ r₀)) (muStar M r₀) ≤ pMin M / 2) :
    (psiVal r₀ v φ - psiStar M r₀ v) ^ 2 ≤
      (4 / (pMin M) ^ 2) * rowL2Sq (softmax (φ r₀)) (muStar M r₀) := by
  have hpmin : 0 < pMin M := pMin_pos M
  have hpsi_log : psiVal r₀ v φ = ∑ y ∈ suppSet M r₀, v y * Real.log (softmax (φ r₀) y) := by
    have h1 : psiVal r₀ v φ = ∑ y ∈ suppSet M r₀, v y * φ r₀ y := by
      unfold psiVal
      rw [← sum_suppSet_add_zeroSet M r₀]
      have hz : ∑ z ∈ zeroSet M r₀, v z * φ r₀ z = 0 := by
        refine Finset.sum_eq_zero (fun z hz => ?_)
        have hnot : z ∉ suppSet M r₀ := fun hm =>
          Finset.disjoint_left.mp (suppSet_disjoint_zeroSet M r₀) hm hz
        rw [hv_supp z hnot, zero_mul]
      linarith only [hz]
    have hZpos : 0 < ∑ z : Fin nX, Real.exp (φ r₀ z) := softmax_denom_pos M.hnX (φ r₀)
    have h2 : ∑ y ∈ suppSet M r₀, v y * Real.log (softmax (φ r₀) y) =
        (∑ y ∈ suppSet M r₀, v y * φ r₀ y) -
          (∑ y ∈ suppSet M r₀, v y) * Real.log (∑ z : Fin nX, Real.exp (φ r₀ z)) := by
      have hterm : ∀ y ∈ suppSet M r₀, v y * Real.log (softmax (φ r₀) y) =
          v y * φ r₀ y - v y * Real.log (∑ z : Fin nX, Real.exp (φ r₀ z)) := fun y _ => by
        unfold softmax
        rw [Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [h1, h2, hv_sum, zero_mul, sub_zero]
  have habs_le : |psiVal r₀ v φ - psiStar M r₀ v| ≤
      (2 / pMin M) * ∑ y ∈ suppSet M r₀, |v y| * |softmax (φ r₀) y - muStar M r₀ y| := by
    rw [hpsi_log]
    unfold psiStar
    rw [← Finset.sum_sub_distrib]
    calc |∑ y ∈ suppSet M r₀, (v y * Real.log (softmax (φ r₀) y) - v y * Real.log (muStar M r₀ y))|
        ≤ ∑ y ∈ suppSet M r₀, |v y * (Real.log (softmax (φ r₀) y) - Real.log (muStar M r₀ y))| := by
          have hrew : ∀ y ∈ suppSet M r₀, v y * Real.log (softmax (φ r₀) y) - v y * Real.log (muStar M r₀ y) =
              v y * (Real.log (softmax (φ r₀) y) - Real.log (muStar M r₀ y)) := fun y _ => by ring
          rw [Finset.sum_congr rfl hrew]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ suppSet M r₀, (2 / pMin M) * (|v y| * |softmax (φ r₀) y - muStar M r₀ y|) := by
          refine Finset.sum_le_sum (fun y hy => ?_)
          have hmy : 0 < muStar M r₀ y := (mem_suppSet_iff M r₀ y).mp hy
          have hpm_le : pMin M ≤ muStar M r₀ y := pMin_le M hmy
          have hdiff : |softmax (φ r₀) y - muStar M r₀ y| ≤ pMin M / 2 := by
            calc |softmax (φ r₀) y - muStar M r₀ y|
                ≤ rowL1 (softmax (φ r₀)) (muStar M r₀) := by
                  unfold rowL1
                  exact Finset.single_le_sum (f := fun z => |softmax (φ r₀) z - muStar M r₀ z|)
                    (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
              _ ≤ pMin M / 2 := hloc
          have hsm_ge : pMin M / 2 ≤ softmax (φ r₀) y := by linarith only [hpm_le, (abs_le.mp hdiff).1]
          have hlog := abs_log_sub_log_le (m := pMin M / 2) (u := softmax (φ r₀) y)
            (v := muStar M r₀ y) (by positivity) hsm_ge (by linarith only [hpm_le, hpmin])
          rw [abs_mul]
          have hmul := mul_le_mul_of_nonneg_left hlog (abs_nonneg (v y))
          have halg : |v y| * (|softmax (φ r₀) y - muStar M r₀ y| / (pMin M / 2)) =
              (2 / pMin M) * (|v y| * |softmax (φ r₀) y - muStar M r₀ y|) := by
            field_simp [hpmin.ne']
          linarith only [hmul, halg]
      _ = (2 / pMin M) * ∑ y ∈ suppSet M r₀, |v y| * |softmax (φ r₀) y - muStar M r₀ y| := by
          rw [← Finset.mul_sum]
  have hsq : (psiVal r₀ v φ - psiStar M r₀ v) ^ 2 ≤
      ((2 / pMin M) * ∑ y ∈ suppSet M r₀, |v y| * |softmax (φ r₀) y - muStar M r₀ y|) ^ 2 := by
    rw [← sq_abs (psiVal r₀ v φ - psiStar M r₀ v)]
    exact sq_le_sq' (by linarith only [abs_nonneg (psiVal r₀ v φ - psiStar M r₀ v), habs_le]) habs_le
  have hcs := cauchy_schwarz_finset (suppSet M r₀) (fun y => |v y|)
    (fun y => |softmax (φ r₀) y - muStar M r₀ y|)
  simp_rw [sq_abs] at hcs
  have hv_le1 : ∑ y ∈ suppSet M r₀, (v y) ^ 2 ≤ 1 := by
    rw [← hv1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hl2_le : ∑ y ∈ suppSet M r₀, (softmax (φ r₀) y - muStar M r₀ y) ^ 2 ≤
      rowL2Sq (softmax (φ r₀)) (muStar M r₀) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hcs2 : (∑ y ∈ suppSet M r₀, |v y| * |softmax (φ r₀) y - muStar M r₀ y|) ^ 2 ≤
      rowL2Sq (softmax (φ r₀)) (muStar M r₀) := by
    have hnn : 0 ≤ ∑ y ∈ suppSet M r₀, (softmax (φ r₀) y - muStar M r₀ y) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    nlinarith only [hcs, hv_le1, hl2_le, hnn]
  rw [mul_pow] at hsq
  have h4 : (2 / pMin M) ^ 2 = 4 / (pMin M) ^ 2 := by ring
  rw [h4] at hsq
  exact le_trans hsq (mul_le_mul_of_nonneg_left hcs2 (by positivity))

lemma abs_psiVal_sub_psiStar_le (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    (hv1 : ∑ y : Fin nX, (v y) ^ 2 = 1) :
    ∀ {k : ℕ} (p : Path nX nA k),
      |psiVal r₀ v (phiAt M p) - psiStar M r₀ v| ≤
        |psiVal r₀ v M.φ₀ - psiStar M r₀ v| + 2 * Gamma M k
  | 0, _ => by simp [phiAt, Gamma]
  | k + 1, (h, ω) => by
      have ih := abs_psiVal_sub_psiStar_le M r₀ v hv1 h
      have hstep_sq : (psiVal r₀ v (stepUpdate M k (phiAt M h) ω) - psiVal r₀ v (phiAt M h)) ^ 2 ≤
          (2 * stepSize M k) ^ 2 := by
        have hrew : psiVal r₀ v (stepUpdate M k (phiAt M h) ω) - psiVal r₀ v (phiAt M h) =
            ∑ y : Fin nX, v y * (stepUpdate M k (phiAt M h) ω r₀ y - phiAt M h r₀ y) := by
          unfold psiVal; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun y _ => by ring)
        rw [hrew]
        have hcs := cauchy_schwarz_finset Finset.univ v
          (fun y => stepUpdate M k (phiAt M h) ω r₀ y - phiAt M h r₀ y)
        rw [hv1, one_mul] at hcs
        have hd := deltaPhi_norm_sq_le M k (phiAt M h) ω r₀
        nlinarith only [hcs, hd, sq_nonneg (stepSize M k)]
      have hstep : |psiVal r₀ v (stepUpdate M k (phiAt M h) ω) - psiVal r₀ v (phiAt M h)| ≤
          2 * stepSize M k := by
        rw [← sq_abs] at hstep_sq
        have h0 : 0 ≤ 2 * stepSize M k := by linarith only [stepSize_nonneg M k]
        nlinarith only [hstep_sq, h0, abs_nonneg (psiVal r₀ v (stepUpdate M k (phiAt M h) ω) - psiVal r₀ v (phiAt M h))]
      have htri : |psiVal r₀ v (stepUpdate M k (phiAt M h) ω) - psiStar M r₀ v| ≤
          |psiVal r₀ v (phiAt M h) - psiStar M r₀ v| +
            |psiVal r₀ v (stepUpdate M k (phiAt M h) ω) - psiVal r₀ v (phiAt M h)| := by
        have heq : psiVal r₀ v (stepUpdate M k (phiAt M h) ω) - psiStar M r₀ v =
            (psiVal r₀ v (phiAt M h) - psiStar M r₀ v) +
              (psiVal r₀ v (stepUpdate M k (phiAt M h) ω) - psiVal r₀ v (phiAt M h)) := by ring
        rw [heq]; exact abs_add_le _ _
      have hG : Gamma M (k + 1) = Gamma M k + stepSize M k := by
        unfold Gamma; exact Finset.sum_range_succ _ k
      simp only [phiAt]
      linarith only [ih, hstep, htri, hG]

lemma psiVal_telescope (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    {m : ℕ} : ∀ {k : ℕ} (hmk : m ≤ k) (p : Path nX nA k),
      (psiVal r₀ v (phiAt M p) - psiStar M r₀ v) - driftSum M r₀ v m hmk p =
        (psiVal r₀ v (phiAt M (prefixPath hmk p)) - psiStar M r₀ v) + noiseSum M r₀ v m hmk p
  | 0, hmk, p => by
      have hm : m = 0 := Nat.le_zero.mp hmk
      subst hm
      rw [prefixPath_self, driftSum_self, noiseSum_self]; ring
  | k + 1, hmk, (h, ω) => by
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · rw [prefixPath_self, driftSum_self, noiseSum_self]; ring
      · have hmk' : m ≤ k := Nat.lt_succ_iff.mp hlt
        have ih := psiVal_telescope M r₀ v hmk' h
        rw [driftSum_step M r₀ v hmk' h ω, noiseSum_step M r₀ v hmk' h ω, prefixPath_step hmk' h ω]
        have hstep := psiVal_step_sub M r₀ v k (phiAt M h) ω
        simp only [phiAt]
        linarith only [ih, hstep]

lemma expAt_add_noiseSum_sq (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    {m : ℕ} (g : Path nX nA m → ℝ) :
    ∀ {k : ℕ} (hmk : m ≤ k),
      expAt M k (fun p => (g (prefixPath hmk p) + noiseSum M r₀ v m hmk p) ^ 2) =
        expAt M m (fun q => (g q) ^ 2) +
          ∑ j ∈ Finset.Ico m k, (stepSize M j) ^ 2 *
            expAt M j (fun q => backupVar M (muAt M q) r₀ v)
  | 0, hmk => by
      have hm : m = 0 := Nat.le_zero.mp hmk
      subst hm
      simp [prefixPath_self, noiseSum_self]
  | k + 1, hmk => by
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · simp [prefixPath_self, noiseSum_self]
      · have hmk' : m ≤ k := Nat.lt_succ_iff.mp hlt
        have ih := expAt_add_noiseSum_sq M r₀ v g hmk'
        rw [expAt_step]
        have hcond : ∀ h : Path nX nA k,
            condExp M (phiAt M h) (fun ω =>
              (g (prefixPath hmk (h, ω)) + noiseSum M r₀ v m hmk (h, ω)) ^ 2) =
            (g (prefixPath hmk' h) + noiseSum M r₀ v m hmk' h) ^ 2 +
              (stepSize M k) ^ 2 * backupVar M (muAt M h) r₀ v := by
          intro h
          have hrew : (fun ω => (g (prefixPath hmk (h, ω)) + noiseSum M r₀ v m hmk (h, ω)) ^ 2) =
              fun ω => (g (prefixPath hmk' h) + noiseSum M r₀ v m hmk' h) ^ 2 +
                (2 * (g (prefixPath hmk' h) + noiseSum M r₀ v m hmk' h) * stepSize M k) *
                  psiNoise M r₀ v (phiAt M h) ω +
                (stepSize M k) ^ 2 * (psiNoise M r₀ v (phiAt M h) ω) ^ 2 := by
            funext ω
            rw [prefixPath_step hmk' h ω, noiseSum_step M r₀ v hmk' h ω]
            ring
          rw [hrew, condExp_add, condExp_add, condExp_const, condExp_const_mul, condExp_psiNoise,
            mul_zero, add_zero, condExp_const_mul, condExp_psiNoise_sq]
          rfl
        have hcongr : expAt M k (fun h => condExp M (phiAt M h) (fun ω =>
            (g (prefixPath hmk (h, ω)) + noiseSum M r₀ v m hmk (h, ω)) ^ 2)) =
            expAt M k (fun h => (g (prefixPath hmk' h) + noiseSum M r₀ v m hmk' h) ^ 2 +
              (stepSize M k) ^ 2 * backupVar M (muAt M h) r₀ v) := by
          unfold expAt; exact Finset.sum_congr rfl (fun h _ => by dsimp only; rw [hcond h])
        rw [hcongr, expAt_add, expAt_const_mul, ih,
          Finset.sum_Ico_succ_top hmk' (fun j => (stepSize M j) ^ 2 *
            expAt M j (fun q => backupVar M (muAt M q) r₀ v))]
        ring

lemma driftSum_sq_le (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    {m : ℕ} : ∀ {k : ℕ} (hmk : m ≤ k) (p : Path nX nA k),
      (driftSum M r₀ v m hmk p) ^ 2 ≤
        (∑ j ∈ Finset.Ico m k, stepSize M j) * driftSqSum M r₀ v m hmk p
  | 0, hmk, p => by
      have hm : m = 0 := Nat.le_zero.mp hmk
      subst hm
      simp [driftSum_self, driftSqSum_self]
  | k + 1, hmk, (h, ω) => by
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · simp [driftSum_self, driftSqSum_self]
      · have hmk' : m ≤ k := Nat.lt_succ_iff.mp hlt
        have ih := driftSum_sq_le M r₀ v hmk' h
        rw [driftSum_step M r₀ v hmk' h ω, driftSqSum_step M r₀ v hmk' h ω,
          Finset.sum_Ico_succ_top hmk' (fun j => stepSize M j)]
        set S := ∑ j ∈ Finset.Ico m k, stepSize M j
        set a := driftSum M r₀ v m hmk' h
        set A := driftSqSum M r₀ v m hmk' h
        set α := stepSize M k
        set d := psiDrift M r₀ v (phiAt M h)
        have hα0 : 0 ≤ α := stepSize_nonneg M k
        rcases eq_or_lt_of_le (Finset.sum_nonneg (fun j _ => stepSize_nonneg M j) : 0 ≤ S) with hS0 | hSpos
        · have hm_eq : m = k := by
            by_contra hne
            have hlt' : m < k := lt_of_le_of_ne hmk' hne
            have hpos_m : 0 < stepSize M m := stepSize_pos M m
            have hle_S : stepSize M m ≤ S :=
              Finset.single_le_sum (fun j _ => stepSize_nonneg M j)
                (Finset.mem_Ico.mpr ⟨le_rfl, hlt'⟩)
            linarith only [hS0, hpos_m, hle_S]
          subst hm_eq
          have ha0 : a = 0 := driftSum_self M r₀ v m h
          have hA0 : A = 0 := driftSqSum_self M r₀ v m h
          have hS_zero : S = 0 := by dsimp only [S]; simp
          rw [hS_zero, ha0, hA0]; ring_nf; exact le_rfl
        · have hkey : 0 ≤ (S * d - a) ^ 2 + (S * A - a ^ 2) := by
            linarith only [sq_nonneg (S * d - a), ih]
          have hmid : 0 ≤ S * d ^ 2 - 2 * a * d + A := by
            have heq : S * (S * d ^ 2 - 2 * a * d + A) = (S * d - a) ^ 2 + (S * A - a ^ 2) := by ring
            nlinarith only [hSpos, hkey, heq]
          nlinarith only [ih, hα0, hmid]

lemma expAt_driftSqSum (M : TabularInstance nX nA) (r₀ : Row nX nA) (v : Fin nX → ℝ)
    {m : ℕ} : ∀ {k : ℕ} (hmk : m ≤ k),
      expAt M k (driftSqSum M r₀ v m hmk) =
        ∑ j ∈ Finset.Ico m k, stepSize M j * expAt M j (fun q => (psiDrift M r₀ v (phiAt M q)) ^ 2)
  | 0, hmk => by
      have hm : m = 0 := Nat.le_zero.mp hmk
      subst hm
      simp [driftSqSum_self, expAt]
  | k + 1, hmk => by
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · simp [driftSqSum_self, expAt]
      · have hmk' : m ≤ k := Nat.lt_succ_iff.mp hlt
        have ih := expAt_driftSqSum M r₀ v hmk'
        rw [expAt_step]
        have hcond : ∀ h : Path nX nA k,
            condExp M (phiAt M h) (fun ω => driftSqSum M r₀ v m hmk (h, ω)) =
              driftSqSum M r₀ v m hmk' h + stepSize M k * (psiDrift M r₀ v (phiAt M h)) ^ 2 := by
          intro h
          have hfun : (fun ω => driftSqSum M r₀ v m hmk (h, ω)) =
              fun _ => driftSqSum M r₀ v m hmk' h + stepSize M k * (psiDrift M r₀ v (phiAt M h)) ^ 2 := by
            funext ω; exact driftSqSum_step M r₀ v hmk' h ω
          rw [hfun, condExp_const]
        have hcongr : expAt M k (fun h => condExp M (phiAt M h) (fun ω => driftSqSum M r₀ v m hmk (h, ω))) =
            expAt M k (fun h => driftSqSum M r₀ v m hmk' h + stepSize M k * (psiDrift M r₀ v (phiAt M h)) ^ 2) := by
          unfold expAt; exact Finset.sum_congr rfl (fun h _ => by dsimp only; rw [hcond h])
        rw [hcongr, expAt_add, expAt_const_mul, ih,
          Finset.sum_Ico_succ_top hmk' (fun j => stepSize M j * expAt M j (fun q => (psiDrift M r₀ v (phiAt M q)) ^ 2))]

lemma variance_window_bounds (M : TabularInstance nX nA) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ K_win : ℕ, 16 ≤ K_win ∧ ∀ k ≥ K_win,
      ∃ m : ℕ, k / 4 ≤ m ∧ m ≤ k ∧
        (∀ j : ℕ, m ≤ j → j < k → stepSize M k ≤ stepSize M j ∧ stepSize M j ≤ 2 * stepSize M k) ∧
        (∑ j ∈ Finset.Ico m k, stepSize M j ≤ 2 * ε₀) ∧
        ((ε₀ / 2) * stepSize M k ≤ ∑ j ∈ Finset.Ico m k, (stepSize M j) ^ 2) ∧
        ((M.c / 2) * (k : ℝ) ^ (-M.b) ≤ stepSize M k) ∧
        ((M.c / 2) * (k : ℝ) ^ (-1 : ℝ) ≤ stepSize M k) := by
  have hcpos : 0 < M.c := M.hc_pos
  have hb0 : 0 < M.b := by linarith [M.hb_gt]
  have h1b : 0 < 1 - M.b := by linarith [M.hb_lt]
  rcases exists_stepSize_le M (ε := ε₀ / 2) (by positivity) with ⟨J_eps, hJ_eps⟩
  let A_win := 4 * (ε₀ / M.c) * (2 : ℝ) ^ M.b
  have hA_win : 0 < A_win := by
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) M.b; positivity
  let K_win := max (max 16 J_eps) (Nat.ceil (A_win ^ (1 / (1 - M.b))) + 1)
  refine ⟨K_win, le_trans (le_max_left _ _) (le_max_left _ _), fun k hk => ?_⟩
  have hk16 : 16 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk_eps : J_eps ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk_ceil : Nat.ceil (A_win ^ (1 / (1 - M.b))) + 1 ≤ k := le_trans (le_max_right _ _) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hαk_pos : 0 < stepSize M k := stepSize_pos M k
  have hαk_le : stepSize M k ≤ ε₀ / 2 := hJ_eps k hk_eps
  let L := Nat.floor (ε₀ / stepSize M k)
  have hL_le_real : (L : ℝ) ≤ ε₀ / stepSize M k := Nat.floor_le (by positivity)
  have hL_ge_real : ε₀ / stepSize M k - 1 ≤ (L : ℝ) := by
    have := Nat.lt_floor_add_one (ε₀ / stepSize M k); linarith only [this]
  have hL_le_k2 : L ≤ k / 2 := by
    have hpow_ge : A_win ≤ (k : ℝ) ^ (1 - M.b) := by
      have hceil : A_win ^ (1 / (1 - M.b)) ≤ (k : ℝ) := by
        have h1 : Nat.ceil (A_win ^ (1 / (1 - M.b))) ≤ k := by omega
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hA_win.le _) hceil h1b.le
      rw [← Real.rpow_mul hA_win.le] at h2
      have hmul : 1 / (1 - M.b) * (1 - M.b) = 1 := by field_simp [h1b.ne']
      rw [hmul, Real.rpow_one] at h2
      exact h2
    have hdiv_le : ε₀ / stepSize M k ≤ (k : ℝ) / 4 := by
      unfold stepSize
      rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ))]
      have hrew : ε₀ / (M.c * ((k + 1 : ℝ) ^ M.b)⁻¹) = (ε₀ / M.c) * (k + 1 : ℝ) ^ M.b := by
        have hp : (k + 1 : ℝ) ^ M.b ≠ 0 := (Real.rpow_pos_of_pos (by positivity) M.b).ne'
        field_simp [hcpos.ne', hp]
      rw [hrew]
      have hk1_le : (k + 1 : ℝ) ^ M.b ≤ (2 : ℝ) ^ M.b * (k : ℝ) ^ M.b := by
        rw [← Real.mul_rpow (by norm_num) hkpos.le]
        have hle2 : (k + 1 : ℝ) ≤ 2 * (k : ℝ) := by
          have hnat : k + 1 ≤ 2 * k := by omega
          exact_mod_cast hnat
        exact Real.rpow_le_rpow (by positivity) hle2 hb0.le
      have hsplit : (k : ℝ) = (k : ℝ) ^ (1 - M.b) * (k : ℝ) ^ M.b := by
        rw [← Real.rpow_add hkpos]
        have hsum1 : 1 - M.b + M.b = 1 := by ring
        rw [hsum1, Real.rpow_one]
      have h1 : (ε₀ / M.c) * (k + 1 : ℝ) ^ M.b ≤ (A_win / 4) * (k : ℝ) ^ M.b := by
        have hm := mul_le_mul_of_nonneg_left hk1_le (by positivity : 0 ≤ ε₀ / M.c)
        have hAeq : (A_win / 4) * (k : ℝ) ^ M.b = (ε₀ / M.c) * ((2 : ℝ) ^ M.b * (k : ℝ) ^ M.b) := by
          dsimp only [A_win]; ring
        linarith only [hm, hAeq]
      have h2 : (A_win / 4) * (k : ℝ) ^ M.b ≤ ((k : ℝ) ^ (1 - M.b) / 4) * (k : ℝ) ^ M.b :=
        mul_le_mul_of_nonneg_right (by linarith only [hpow_ge]) (Real.rpow_nonneg hkpos.le M.b)
      have h3 : ((k : ℝ) ^ (1 - M.b) / 4) * (k : ℝ) ^ M.b = (k : ℝ) / 4 := by
        calc ((k : ℝ) ^ (1 - M.b) / 4) * (k : ℝ) ^ M.b
            = ((k : ℝ) ^ (1 - M.b) * (k : ℝ) ^ M.b) / 4 := by ring
          _ = (k : ℝ) / 4 := by rw [← hsplit]
      linarith only [h1, h2, h3]
    have hL_real : (L : ℝ) ≤ ((k / 2 : ℕ) : ℝ) := by
      have hk4_le : (k : ℝ) / 4 ≤ ((k / 2 : ℕ) : ℝ) := by
        have hnat : k ≤ 4 * (k / 2) := by omega
        have hreal : (k : ℝ) ≤ 4 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith only [hreal]
      linarith only [hL_le_real, hdiv_le, hk4_le]
    exact_mod_cast hL_real
  let m := k - L
  have hmk : m ≤ k := by omega
  have hk4_le_m : k / 4 ≤ m := by omega
  have hcard_Ico : (k - m : ℕ) = L := by omega
  have hα_range : ∀ j : ℕ, m ≤ j → j < k →
      stepSize M k ≤ stepSize M j ∧ stepSize M j ≤ 2 * stepSize M k := by
    intro j hmj hjk
    refine ⟨stepSize_antitone M hjk.le, ?_⟩
    unfold stepSize
    have hle2 : (k + 1 : ℝ) ≤ 2 * (j + 1 : ℝ) := by
      have hnat : k + 1 ≤ 2 * (j + 1) := by omega
      exact_mod_cast hnat
    have hj1_pos : (0 : ℝ) < (j + 1 : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hpow : (k + 1 : ℝ) ^ M.b ≤ 2 * (j + 1 : ℝ) ^ M.b := by
      have h1 : (k + 1 : ℝ) ^ M.b ≤ (2 * (j + 1 : ℝ)) ^ M.b :=
        Real.rpow_le_rpow hk1_pos.le hle2 hb0.le
      rw [Real.mul_rpow (by norm_num) hj1_pos.le] at h1
      have h2b : (2 : ℝ) ^ M.b ≤ 2 := by
        calc (2 : ℝ) ^ M.b ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) M.hb_lt.le
          _ = 2 := Real.rpow_one 2
      have h2 := mul_le_mul_of_nonneg_right h2b (Real.rpow_nonneg hj1_pos.le M.b)
      linarith only [h1, h2]
    rw [Real.rpow_neg hj1_pos.le, Real.rpow_neg hk1_pos.le]
    have hpk : 0 < (k + 1 : ℝ) ^ M.b := Real.rpow_pos_of_pos hk1_pos M.b
    have hinv : ((j + 1 : ℝ) ^ M.b)⁻¹ ≤ 2 * ((k + 1 : ℝ) ^ M.b)⁻¹ := by
      have hhalf : (k + 1 : ℝ) ^ M.b / 2 ≤ (j + 1 : ℝ) ^ M.b := by linarith only [hpow]
      have h1 := inv_anti₀ (by positivity : 0 < (k + 1 : ℝ) ^ M.b / 2) hhalf
      rw [inv_div] at h1
      have h2 : 2 / (k + 1 : ℝ) ^ M.b = 2 * ((k + 1 : ℝ) ^ M.b)⁻¹ := by ring
      linarith only [h1, h2]
    have hmul := mul_le_mul_of_nonneg_left hinv hcpos.le
    linarith only [hmul]
  have hsum_α_le : ∑ j ∈ Finset.Ico m k, stepSize M j ≤ 2 * ε₀ := by
    calc ∑ j ∈ Finset.Ico m k, stepSize M j
        ≤ ∑ _j ∈ Finset.Ico m k, (2 * stepSize M k) :=
          Finset.sum_le_sum (fun j hj => (hα_range j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2).2)
      _ = (L : ℝ) * (2 * stepSize M k) := by
          rw [Finset.sum_const, Nat.card_Ico, hcard_Ico, nsmul_eq_mul]
      _ ≤ (ε₀ / stepSize M k) * (2 * stepSize M k) :=
          mul_le_mul_of_nonneg_right hL_le_real (by positivity)
      _ = 2 * ε₀ := by field_simp [hαk_pos.ne']
  have hsum_αsq_ge : (ε₀ / 2) * stepSize M k ≤ ∑ j ∈ Finset.Ico m k, (stepSize M j) ^ 2 := by
    calc (ε₀ / 2) * stepSize M k
        ≤ (ε₀ / stepSize M k - 1) * (stepSize M k) ^ 2 := by
          have heq : (ε₀ / stepSize M k - 1) * (stepSize M k) ^ 2 =
              (ε₀ - stepSize M k) * stepSize M k := by field_simp [hαk_pos.ne']
          rw [heq]
          exact mul_le_mul_of_nonneg_right (by linarith only [hαk_le]) hαk_pos.le
      _ ≤ (L : ℝ) * (stepSize M k) ^ 2 :=
          mul_le_mul_of_nonneg_right hL_ge_real (sq_nonneg _)
      _ = ∑ _j ∈ Finset.Ico m k, (stepSize M k) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Ico, hcard_Ico, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.Ico m k, (stepSize M j) ^ 2 := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have h1 := (hα_range j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2).1
          exact sq_le_sq' (by linarith only [hαk_pos, h1]) h1
  have hα_ge : (M.c / 2) * (k : ℝ) ^ (-M.b) ≤ stepSize M k := by
    unfold stepSize
    have hle2 : (k + 1 : ℝ) ≤ 2 * (k : ℝ) := by
      have hnat : k + 1 ≤ 2 * k := by omega
      exact_mod_cast hnat
    have hpow : (k + 1 : ℝ) ^ M.b ≤ 2 * (k : ℝ) ^ M.b := by
      have h1 : (k + 1 : ℝ) ^ M.b ≤ (2 * (k : ℝ)) ^ M.b :=
        Real.rpow_le_rpow (by positivity) hle2 hb0.le
      rw [Real.mul_rpow (by norm_num) hkpos.le] at h1
      have h2b : (2 : ℝ) ^ M.b ≤ 2 := by
        calc (2 : ℝ) ^ M.b ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) M.hb_lt.le
          _ = 2 := Real.rpow_one 2
      have h2 := mul_le_mul_of_nonneg_right h2b (Real.rpow_nonneg hkpos.le M.b)
      linarith only [h1, h2]
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ)), Real.rpow_neg hkpos.le]
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos (by positivity) M.b) hpow
    have hmul := mul_le_mul_of_nonneg_left hinv hcpos.le
    have hrew : M.c * (2 * (k : ℝ) ^ M.b)⁻¹ = (M.c / 2) * ((k : ℝ) ^ M.b)⁻¹ := by ring
    linarith only [hmul, hrew]
  have hα_ge_inv : (M.c / 2) * (k : ℝ) ^ (-1 : ℝ) ≤ stepSize M k := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hr := Real.rpow_le_rpow_of_exponent_le hk1 (by linarith [M.hb_lt] : (-1 : ℝ) ≤ -M.b)
    have hmul := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ M.c / 2)
    linarith only [hmul, hα_ge]
  exact ⟨m, hk4_le_m, hmk, hα_range, hsum_α_le, hsum_αsq_ge, hα_ge, hα_ge_inv⟩

-- Proposition 5: Backup-variance lower bound
theorem variance_lower_bound (M : TabularInstance nX nA)
    (hV : HasBackupVariance M) (hcase : ¬ HasZeroTarget M ∨ M.b ≤ 2 / 3) :
    IsBigOmega (totalErr M) (fun k => (k : ℝ) ^ (-M.b)) := by
  rcases totalErr_uniform_upper M (totalErr_isBigO_pow_neg_b M hV hcase) with ⟨C_up, hC_up, hRup⟩
  rcases exists_pos_support_dir M hV with ⟨r₀, v, hv_supp, hv_sum, hv1, hσ0⟩
  let σ0sq := backupVar M (muStar M) r₀ v
  have hcpos : 0 < M.c := M.hc_pos
  have hpmin : 0 < pMin M := pMin_pos M
  have h1b : 0 < 1 - M.b := by linarith [M.hb_lt]
  let δ₃ := min (pMin M / 2) (σ0sq / 16)
  have hδ₃ : 0 < δ₃ := lt_min (by positivity) (by positivity)
  let ε₀ := M.c * σ0sq / (1024 * C_up)
  have hε₀ : 0 < ε₀ := by positivity
  let Dψ := |psiVal r₀ v M.φ₀ - psiStar M r₀ v| + 2 * M.c / (1 - M.b)
  have hDψ : 0 < Dψ := by
    have h1 : 0 ≤ |psiVal r₀ v M.φ₀ - psiStar M r₀ v| := abs_nonneg _
    have h2 : 0 < 2 * M.c / (1 - M.b) := by positivity
    linarith only [h1, h2]
  rcases variance_window_bounds M hε₀ with ⟨K_win, hK_win16, hWin⟩
  rcases high_prob_localization_superPolySmall M hδ₃ 0 (1 / 2) (by norm_num) with ⟨K_loc1, hK_loc1⟩
  let ε_tail := σ0sq * ε₀ * M.c / (128 * (Dψ ^ 2 + 1))
  have hε_tail : 0 < ε_tail := by positivity
  rcases high_prob_localization_superPolySmall M hδ₃ 3 ε_tail hε_tail with ⟨K_loc2, hK_loc2⟩
  let K₀ := max K_win (max K_loc1 K_loc2)
  let c_lb := (pMin M) ^ 2 * σ0sq * ε₀ * M.c / 512
  refine ⟨c_lb, by positivity, K₀, fun k hk => ?_⟩
  have hk_win : K_win ≤ k := le_trans (le_max_left _ _) hk
  have hk16 : 16 ≤ k := le_trans hK_win16 hk_win
  have hk_loc1 : K_loc1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk_loc2 : K_loc2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases hWin k hk_win with ⟨m, hk4_le_m, hmk, hα_range, hsum_α_le, hsum_αsq_ge, hα_ge, hα_ge_inv⟩
  -- Lower bound on orthogonality RHS
  have hbad_le_half : probAt M k (BadLocEvent M δ₃ k) ≤ 1 / 2 := by
    have h := hK_loc1 k hk_loc1
    dsimp only at h
    rw [neg_zero, Real.rpow_zero, mul_one] at h
    exact h
  have hvar_j_ge : ∀ j : ℕ, m ≤ j → j < k →
      σ0sq / 4 ≤ expAt M j (fun q => backupVar M (muAt M q) r₀ v) := by
    intro j hmj hjk
    have hjk_le : j ≤ k := hjk.le
    rw [← expAt_prefix M hjk_le (fun q => backupVar M (muAt M q) r₀ v)]
    have hpt : ∀ p : Path nX nA k, 0 < pathProb M p →
        (σ0sq / 2) * (by classical exact if ¬ BadLocEvent M δ₃ k p then 1 else 0) ≤
          backupVar M (muAt M (prefixPath hjk_le p)) r₀ v := by
      intro p _
      classical
      by_cases hbad : BadLocEvent M δ₃ k p
      · simp only [hbad, not_true_eq_false, ↓reduceIte, mul_zero]
        unfold backupVar
        exact Finset.sum_nonneg (fun o _ =>
          mul_nonneg (mul_nonneg (Q_nonneg M r₀ o.1)
            (softmax_nonneg M.hnX (phiAt M (prefixPath hjk_le p) o.1) o.2)) (sq_nonneg _))
      · simp only [hbad, not_false_eq_true, ↓reduceIte, mul_one]
        have hgood : StillGood M δ₃ (k / 4) p := by
          by_contra hnot
          exact hbad ((not_StillGood_iff_BadLoc M δ₃ k p).mp hnot)
        have hloc_j : ∀ r : Row nX nA, rowL1 (muAt M (prefixPath hjk_le p) r) (muStar M r) ≤ δ₃ :=
          hgood j hjk_le (le_trans hk4_le_m hmj)
        have hge := backupVar_ge_on_loc M r₀ v hv1 (muAt M (prefixPath hjk_le p))
          (fun r y => softmax_nonneg M.hnX _ y) (fun r => softmax_sum M.hnX _) hδ₃.le hloc_j
        have h8 : 8 * δ₃ ≤ σ0sq / 2 := by
          have hmin : δ₃ ≤ σ0sq / 16 := min_le_right (pMin M / 2) (σ0sq / 16)
          linarith only [hmin]
        linarith only [hge, h8]
    have hm := expAt_mono M k hpt
    rw [expAt_const_mul] at hm
    have hprob_eq : expAt M k (fun p => by classical exact if ¬ BadLocEvent M δ₃ k p then 1 else 0) =
        probAt M k (fun p => ¬ BadLocEvent M δ₃ k p) := by
      unfold probAt; congr 1; funext p; by_cases h : BadLocEvent M δ₃ k p <;> simp [h]
    rw [hprob_eq, probAt_compl M k (BadLocEvent M δ₃ k)] at hm
    nlinarith only [hm, hbad_le_half, hσ0]
  have hrhs_ge : (σ0sq * ε₀ / 8) * stepSize M k ≤
      expAt M k (fun p => ((psiVal r₀ v (phiAt M (prefixPath hmk p)) - psiStar M r₀ v) +
        noiseSum M r₀ v m hmk p) ^ 2) := by
    rw [expAt_add_noiseSum_sq M r₀ v (fun q => psiVal r₀ v (phiAt M q) - psiStar M r₀ v) hmk]
    have h0 : 0 ≤ expAt M m (fun q => (psiVal r₀ v (phiAt M q) - psiStar M r₀ v) ^ 2) :=
      expAt_nonneg M m (fun _ _ => sq_nonneg _)
    have hsum : (σ0sq / 4) * (∑ j ∈ Finset.Ico m k, (stepSize M j) ^ 2) ≤
        ∑ j ∈ Finset.Ico m k, (stepSize M j) ^ 2 * expAt M j (fun q => backupVar M (muAt M q) r₀ v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hge := hvar_j_ge j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
      have hmul := mul_le_mul_of_nonneg_left hge (sq_nonneg (stepSize M j))
      linarith only [hmul]
    have hmul := mul_le_mul_of_nonneg_left hsum_αsq_ge (by positivity : 0 ≤ σ0sq / 4)
    linarith only [h0, hsum, hmul]
  -- Upper bound on LHS = E[((ψ_k - ψ*) - driftSum)^2]
  have hlhs_le : expAt M k (fun p => ((psiVal r₀ v (phiAt M p) - psiStar M r₀ v) -
      driftSum M r₀ v m hmk p) ^ 2) ≤
      2 * expAt M k (fun p => (psiVal r₀ v (phiAt M p) - psiStar M r₀ v) ^ 2) +
      2 * expAt M k (fun p => (driftSum M r₀ v m hmk p) ^ 2) := by
    have hpt : ∀ p : Path nX nA k, 0 < pathProb M p →
        ((psiVal r₀ v (phiAt M p) - psiStar M r₀ v) - driftSum M r₀ v m hmk p) ^ 2 ≤
          2 * (psiVal r₀ v (phiAt M p) - psiStar M r₀ v) ^ 2 + 2 * (driftSum M r₀ v m hmk p) ^ 2 := by
      intro p _; nlinarith [sq_nonneg ((psiVal r₀ v (phiAt M p) - psiStar M r₀ v) + driftSum M r₀ v m hmk p)]
    have hm := expAt_mono M k hpt
    rwa [expAt_add, expAt_const_mul, expAt_const_mul] at hm
  -- Bound 2 E[(ψ_k - ψ*)^2] ≤ (8 / pMin^2) R_k + (σ0sq ε₀ / 32) α_k
  have hpsi_sq_le : 2 * expAt M k (fun p => (psiVal r₀ v (phiAt M p) - psiStar M r₀ v) ^ 2) ≤
      (8 / (pMin M) ^ 2) * totalErr M k + (σ0sq * ε₀ / 32) * stepSize M k := by
    have hpt : ∀ p : Path nX nA k, 0 < pathProb M p →
        (psiVal r₀ v (phiAt M p) - psiStar M r₀ v) ^ 2 ≤
          (4 / (pMin M) ^ 2) * (∑ r : Row nX nA, rowL2Sq (muAt M p r) (muStar M r)) +
          (Dψ ^ 2 * (k : ℝ) ^ 2) * (by classical exact if BadLocEvent M δ₃ k p then 1 else 0) := by
      intro p _
      classical
      by_cases hbad : BadLocEvent M δ₃ k p
      · simp only [hbad, ↓reduceIte, mul_one]
        have habs := abs_psiVal_sub_psiStar_le M r₀ v hv1 p
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have hG : Gamma M k ≤ (M.c / (1 - M.b)) * (k : ℝ) := by
          have h1 := Gamma_le M k
          have hpow : (k : ℝ) ^ (1 - M.b) ≤ (k : ℝ) := by
            calc (k : ℝ) ^ (1 - M.b) ≤ (k : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hk1 (by linarith [M.hb_gt])
              _ = (k : ℝ) := Real.rpow_one _
          have hm := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ M.c / (1 - M.b))
          linarith only [h1, hm]
        have hle_Dk : |psiVal r₀ v (phiAt M p) - psiStar M r₀ v| ≤ Dψ * (k : ℝ) := by
          have h1 : |psiVal r₀ v M.φ₀ - psiStar M r₀ v| ≤ |psiVal r₀ v M.φ₀ - psiStar M r₀ v| * (k : ℝ) := by
            nlinarith only [hk1, abs_nonneg (psiVal r₀ v M.φ₀ - psiStar M r₀ v)]
          have hDmul : Dψ * (k : ℝ) = |psiVal r₀ v M.φ₀ - psiStar M r₀ v| * (k : ℝ) +
              2 * ((M.c / (1 - M.b)) * (k : ℝ)) := by dsimp only [Dψ]; ring
          linarith only [habs, hG, h1, hDmul]
        have hsq : (psiVal r₀ v (phiAt M p) - psiStar M r₀ v) ^ 2 ≤ Dψ ^ 2 * (k : ℝ) ^ 2 := by
          rw [← sq_abs (psiVal r₀ v (phiAt M p) - psiStar M r₀ v), ← mul_pow]
          exact sq_le_sq' (by linarith only [abs_nonneg (psiVal r₀ v (phiAt M p) - psiStar M r₀ v), hle_Dk]) hle_Dk
        have hnn : 0 ≤ (4 / (pMin M) ^ 2) * ∑ r : Row nX nA, rowL2Sq (muAt M p r) (muStar M r) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
        linarith only [hsq, hnn]
      · simp only [hbad, ↓reduceIte, mul_zero, add_zero]
        have hgood : StillGood M δ₃ (k / 4) p := by
          by_contra hnot; exact hbad ((not_StillGood_iff_BadLoc M δ₃ k p).mp hnot)
        have hloc_r0 : rowL1 (softmax (phiAt M p r₀)) (muStar M r₀) ≤ pMin M / 2 :=
          le_trans (StillGood_self_loc M δ₃ (by omega : k / 4 ≤ k) p hgood r₀) (min_le_left _ _)
        have h1 := psiVal_sub_psiStar_sq_on_loc M r₀ v hv_supp hv_sum hv1 (phiAt M p) hloc_r0
        have h2 : rowL2Sq (softmax (phiAt M p r₀)) (muStar M r₀) ≤
            ∑ r : Row nX nA, rowL2Sq (muAt M p r) (muStar M r) :=
          Finset.single_le_sum (f := fun r => rowL2Sq (muAt M p r) (muStar M r))
            (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ r₀)
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hm := expAt_mono M k hpt
    rw [expAt_add, expAt_const_mul, expAt_const_mul] at hm
    have hprob_eq : expAt M k (fun p => by classical exact if BadLocEvent M δ₃ k p then 1 else 0) =
        probAt M k (BadLocEvent M δ₃ k) := rfl
    rw [hprob_eq] at hm
    change expAt M k (fun p => (psiVal r₀ v (phiAt M p) - psiStar M r₀ v) ^ 2) ≤
      (4 / (pMin M) ^ 2) * totalErr M k + (Dψ ^ 2 * (k : ℝ) ^ 2) * probAt M k (BadLocEvent M δ₃ k) at hm
    have htail_le : 2 * (Dψ ^ 2 * (k : ℝ) ^ 2) * probAt M k (BadLocEvent M δ₃ k) ≤
        (σ0sq * ε₀ / 32) * stepSize M k := by
      have hloc2 := hK_loc2 k hk_loc2
      dsimp only at hloc2
      have hk23 : (k : ℝ) ^ 2 * (k : ℝ) ^ (-3 : ℝ) = (k : ℝ) ^ (-1 : ℝ) := by
        rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_add hkpos]
        congr 1; norm_num
      have h1 : 2 * (Dψ ^ 2 * (k : ℝ) ^ 2) * probAt M k (BadLocEvent M δ₃ k) ≤
          2 * Dψ ^ 2 * ε_tail * (k : ℝ) ^ (-1 : ℝ) := by
        have hm1 := mul_le_mul_of_nonneg_left hloc2 (by positivity : 0 ≤ 2 * (Dψ ^ 2 * (k : ℝ) ^ 2))
        have heq : 2 * (Dψ ^ 2 * (k : ℝ) ^ 2) * (ε_tail * (k : ℝ) ^ (-3 : ℝ)) =
            2 * Dψ ^ 2 * ε_tail * (k : ℝ) ^ (-1 : ℝ) := by rw [← hk23]; ring
        linarith only [hm1, heq]
      have h2 : 2 * Dψ ^ 2 * ε_tail ≤ (σ0sq * ε₀ / 32) * (M.c / 2) := by
        dsimp only [ε_tail]
        have hden : 0 < Dψ ^ 2 + 1 := by positivity
        have hfrac : Dψ ^ 2 / (Dψ ^ 2 + 1) ≤ 1 := (div_le_one hden).mpr (by linarith)
        have hrew : 2 * Dψ ^ 2 * (σ0sq * ε₀ * M.c / (128 * (Dψ ^ 2 + 1))) =
            ((σ0sq * ε₀ / 32) * (M.c / 2)) * (Dψ ^ 2 / (Dψ ^ 2 + 1)) := by
          field_simp [hden.ne']; ring
        rw [hrew]
        exact mul_le_of_le_one_right (by positivity) hfrac
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hkpos.le (-1 : ℝ))
      have h4 := mul_le_mul_of_nonneg_left hα_ge_inv (by positivity : 0 ≤ σ0sq * ε₀ / 32)
      linarith only [h1, h3, h4]
    have h24 : 2 * ((4 / (pMin M) ^ 2) * totalErr M k) = (8 / (pMin M) ^ 2) * totalErr M k := by ring
    linarith only [hm, htail_le, h24]
  -- Bound 2 E[driftSum^2] ≤ (σ0sq ε₀ / 16) α_k
  have hdrift_sq_le : 2 * expAt M k (fun p => (driftSum M r₀ v m hmk p) ^ 2) ≤
      (σ0sq * ε₀ / 16) * stepSize M k := by
    have h1 : expAt M k (fun p => (driftSum M r₀ v m hmk p) ^ 2) ≤
        (∑ j ∈ Finset.Ico m k, stepSize M j) * expAt M k (driftSqSum M r₀ v m hmk) := by
      have hm := expAt_mono M k (fun p _ => driftSum_sq_le M r₀ v hmk p)
      rwa [expAt_const_mul] at hm
    rw [expAt_driftSqSum M r₀ v hmk] at h1
    have hsum_drift : ∑ j ∈ Finset.Ico m k, stepSize M j *
        expAt M j (fun q => (psiDrift M r₀ v (phiAt M q)) ^ 2) ≤
        (8 * C_up / M.c) * stepSize M k * (∑ j ∈ Finset.Ico m k, stepSize M j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hmj : m ≤ j := (Finset.mem_Ico.mp hj).1
      have hjk : j < k := (Finset.mem_Ico.mp hj).2
      have hd_j : expAt M j (fun q => (psiDrift M r₀ v (phiAt M q)) ^ 2) ≤ 4 * totalErr M j := by
        have hm := expAt_mono M j (fun q _ => psiDrift_sq_le M r₀ v hv1 (phiAt M q))
        rwa [expAt_const_mul] at hm
      have hRj : totalErr M j ≤ (2 * C_up / M.c) * stepSize M k := by
        have h1 := hRup j
        have hαj : ((j + 1 : ℝ) ^ (-M.b)) = stepSize M j / M.c := by
          unfold stepSize; field_simp [hcpos.ne']
        have h2 := (hα_range j hmj hjk).2
        rw [hαj] at h1
        have h3 : C_up * (stepSize M j / M.c) ≤ (2 * C_up / M.c) * stepSize M k := by
          have hm := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C_up / M.c)
          have hl : C_up * (stepSize M j / M.c) = (C_up / M.c) * stepSize M j := by ring
          have hr : (C_up / M.c) * (2 * stepSize M k) = (2 * C_up / M.c) * stepSize M k := by ring
          linarith only [hm, hl, hr]
        linarith only [h1, h3]
      have hd_bound : expAt M j (fun q => (psiDrift M r₀ v (phiAt M q)) ^ 2) ≤
          4 * ((2 * C_up / M.c) * stepSize M k) := by
        linarith only [hd_j, hRj]
      have hmul := mul_le_mul_of_nonneg_left hd_bound (stepSize_nonneg M j)
      have heq : stepSize M j * (4 * ((2 * C_up / M.c) * stepSize M k)) =
          (8 * C_up / M.c) * stepSize M k * stepSize M j := by ring
      linarith only [hmul, heq]
    have hsum_α0 : 0 ≤ ∑ j ∈ Finset.Ico m k, stepSize M j :=
      Finset.sum_nonneg (fun j _ => stepSize_nonneg M j)
    have h2 : expAt M k (fun p => (driftSum M r₀ v m hmk p) ^ 2) ≤
        (8 * C_up / M.c) * stepSize M k * (2 * ε₀) ^ 2 := by
      have hsq : (∑ j ∈ Finset.Ico m k, stepSize M j) ^ 2 ≤ (2 * ε₀) ^ 2 :=
        sq_le_sq' (by linarith only [hsum_α0, hsum_α_le]) hsum_α_le
      have hmul1 := mul_le_mul_of_nonneg_left hsum_drift hsum_α0
      have hmul2 := mul_le_mul_of_nonneg_left hsq
        (mul_nonneg (by positivity : 0 ≤ 8 * C_up / M.c) (stepSize_nonneg M k))
      have heq : (∑ j ∈ Finset.Ico m k, stepSize M j) *
          ((8 * C_up / M.c) * stepSize M k * ∑ j ∈ Finset.Ico m k, stepSize M j) =
          (8 * C_up / M.c) * stepSize M k * (∑ j ∈ Finset.Ico m k, stepSize M j) ^ 2 := by ring
      linarith only [h1, hmul1, hmul2, heq]
    have hconst : 2 * ((8 * C_up / M.c) * stepSize M k * (2 * ε₀) ^ 2) =
        (σ0sq * ε₀ / 16) * stepSize M k := by
      dsimp only [ε₀]
      field_simp [hcpos.ne', hC_up.ne']; ring
    linarith only [h2, hconst]
  -- Combine lower and upper bounds
  have heq_tele : expAt M k (fun p => ((psiVal r₀ v (phiAt M p) - psiStar M r₀ v) -
      driftSum M r₀ v m hmk p) ^ 2) =
      expAt M k (fun p => ((psiVal r₀ v (phiAt M (prefixPath hmk p)) - psiStar M r₀ v) +
        noiseSum M r₀ v m hmk p) ^ 2) := by
    unfold expAt
    refine Finset.sum_congr rfl (fun p _ => ?_)
    dsimp only
    rw [psiVal_telescope M r₀ v hmk p]
  have hRk_ge_α : ((pMin M) ^ 2 * σ0sq * ε₀ / 256) * stepSize M k ≤ totalErr M k := by
    have hdiff : (σ0sq * ε₀ / 32) * stepSize M k ≤ (8 / (pMin M) ^ 2) * totalErr M k := by
      linarith only [hrhs_ge, heq_tele, hlhs_le, hpsi_sq_le, hdrift_sq_le]
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ (pMin M) ^ 2 / 8)
    have hl : (pMin M) ^ 2 / 8 * ((σ0sq * ε₀ / 32) * stepSize M k) =
        ((pMin M) ^ 2 * σ0sq * ε₀ / 256) * stepSize M k := by ring
    have hr : (pMin M) ^ 2 / 8 * ((8 / (pMin M) ^ 2) * totalErr M k) = totalErr M k := by
      field_simp [hpmin.ne']
    linarith only [hmul, hl, hr]
  have hmul := mul_le_mul_of_nonneg_left hα_ge (by positivity : 0 ≤ (pMin M) ^ 2 * σ0sq * ε₀ / 256)
  have hclb_eq : c_lb * (k : ℝ) ^ (-M.b) =
      ((pMin M) ^ 2 * σ0sq * ε₀ / 256) * ((M.c / 2) * (k : ℝ) ^ (-M.b)) := by
    dsimp only [c_lb]; ring
  linarith only [hRk_ge_α, hmul, hclb_eq]

-- ============================================================================
-- Section 9: Complete 4-Regime Sharp Asymptotic Theorem
-- ============================================================================

lemma rowZeroErr_le_zeroErr (M : TabularInstance nX nA) (r : Row nX nA) (k : ℕ) :
    rowZeroErr M r k ≤ zeroErr M k := by
  rw [zeroErr_eq_sum_rowZeroErr M k]
  refine Finset.single_le_sum (f := fun r' => rowZeroErr M r' k) (fun r' _ => ?_) (Finset.mem_univ r)
  unfold rowZeroErr
  refine expAt_nonneg M k (fun p _ => Finset.sum_nonneg (fun z _ => ?_))
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

lemma rowZeroErr_isBigO (M : TabularInstance nX nA) (r : Row nX nA) :
    IsBigO (rowZeroErr M r) (fun k => (k : ℝ) ^ (-(2 * (1 - M.b)))) := by
  rcases zeroErr_isBigO M with ⟨C, hC, K, hK⟩
  exact ⟨C, hC, K, fun k hk => le_trans (rowZeroErr_le_zeroErr M r k) (hK k hk)⟩

theorem rowZeroErr_isTheta (M : TabularInstance nX nA) (r : Row nX nA)
    (hZ : (zeroSet M r).Nonempty) :
    IsTheta (rowZeroErr M r) (fun k => (k : ℝ) ^ (-(2 * (1 - M.b)))) :=
  ⟨rowZeroErr_isBigOmega M r hZ, rowZeroErr_isBigO M r⟩

theorem zeroErr_isTheta (M : TabularInstance nX nA) (hZ : HasZeroTarget M) :
    IsTheta (zeroErr M) (fun k => (k : ℝ) ^ (-(2 * (1 - M.b)))) := by
  refine ⟨?_, zeroErr_isBigO M⟩
  rcases hZ with ⟨r, z, hz⟩
  have hne : (zeroSet M r).Nonempty := ⟨z, (mem_zeroSet_iff M r z).mpr hz⟩
  rcases rowZeroErr_isBigOmega M r hne with ⟨c, hc, K, hK⟩
  exact ⟨c, hc, K, fun k hk => le_trans (hK k hk) (rowZeroErr_le_zeroErr M r k)⟩

lemma totalErr_ge_zeroErr (M : TabularInstance nX nA) (k : ℕ) :
    zeroErr M k ≤ totalErr M k := by
  unfold zeroErr totalErr
  refine expAt_mono M k (fun p _ => Finset.sum_le_sum (fun r _ => ?_))
  unfold rowL2Sq
  refine Finset.sum_le_sum (fun z _ => ?_)
  split_ifs with h0
  · rw [h0, sub_zero]
  · exact sq_nonneg _

theorem regime1_trivial (M : TabularInstance nX nA)
    (h1 : ¬ HasZeroTarget M ∧ ¬ HasBackupVariance M) (k : ℕ) :
    totalErr M k = 0 :=
  totalErr_eq_zero_of_card_one M ((not_Z_and_not_V_iff_card_one M).mp h1) k

theorem regime2_interior (M : TabularInstance nX nA)
    (h2 : ¬ HasZeroTarget M ∧ HasBackupVariance M) :
    IsTheta (totalErr M) (fun k => (k : ℝ) ^ (-M.b)) :=
  ⟨variance_lower_bound M h2.2 (Or.inl h2.1),
   totalErr_isBigO_pow_neg_b M h2.2 (Or.inl h2.1)⟩

theorem regime3_boundary_det (M : TabularInstance nX nA)
    (h3 : HasZeroTarget M ∧ ¬ HasBackupVariance M) :
    IsTheta (totalErr M) (fun k => (k : ℝ) ^ (-(2 * (1 - M.b)))) := by
  constructor
  · rcases (zeroErr_isTheta M h3.1).1 with ⟨c, hc, K, hK⟩
    exact ⟨c, hc, K, fun k hk => le_trans (hK k hk) (totalErr_ge_zeroErr M k)⟩
  · rcases universal_upper_bound M with ⟨C, hC, K, hK⟩
    refine ⟨C, hC, K, fun k hk => ?_⟩
    have hbound := hK k hk
    have hup : upperRate M k = (k : ℝ) ^ (-(2 * (1 - M.b))) := by
      unfold upperRate; classical rw [if_pos h3.1, if_neg h3.2, add_zero]
    rwa [hup] at hbound

theorem regime4_mixed (M : TabularInstance nX nA)
    (h4 : HasZeroTarget M ∧ HasBackupVariance M) :
    IsTheta (totalErr M) (fun k => (k : ℝ) ^ (-min M.b (2 * (1 - M.b)))) := by
  constructor
  · by_cases hble : M.b ≤ 2 / 3
    · have hmin : min M.b (2 * (1 - M.b)) = M.b := min_eq_left (by linarith)
      simp_rw [hmin]
      exact variance_lower_bound M h4.2 (Or.inr hble)
    · have hbgt : 2 / 3 < M.b := not_le.mp hble
      have hmin : min M.b (2 * (1 - M.b)) = 2 * (1 - M.b) := min_eq_right (by linarith)
      simp_rw [hmin]
      rcases (zeroErr_isTheta M h4.1).1 with ⟨c, hc, K, hK⟩
      exact ⟨c, hc, K, fun k hk => le_trans (hK k hk) (totalErr_ge_zeroErr M k)⟩
  · rcases universal_upper_bound M with ⟨C, hC, K, hK⟩
    refine ⟨2 * C, by positivity, max 1 K, fun k hk => ?_⟩
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hk)
    have hbound := hK k (le_trans (le_max_right _ _) hk)
    have hup : upperRate M k ≤ 2 * (k : ℝ) ^ (-min M.b (2 * (1 - M.b))) := by
      unfold upperRate; classical rw [if_pos h4.1, if_pos h4.2]
      have h1 := Real.rpow_le_rpow_of_exponent_le hk1
        (neg_le_neg (min_le_right M.b (2 * (1 - M.b))))
      have h2 := Real.rpow_le_rpow_of_exponent_le hk1
        (neg_le_neg (min_le_left M.b (2 * (1 - M.b))))
      linarith only [h1, h2]
    have hmul := mul_le_mul_of_nonneg_left hup hC.le
    linarith only [hbound, hmul]

theorem regime4_mixed_piecewise (M : TabularInstance nX nA)
    (h4 : HasZeroTarget M ∧ HasBackupVariance M) :
    (M.b < 2 / 3 → IsTheta (totalErr M) (fun k => (k : ℝ) ^ (-M.b))) ∧
    (M.b = 2 / 3 → IsTheta (totalErr M) (fun k => (k : ℝ) ^ (-(2 / 3 : ℝ)))) ∧
    (2 / 3 < M.b → IsTheta (totalErr M) (fun k => (k : ℝ) ^ (-(2 * (1 - M.b))))) := by
  have hm := regime4_mixed M h4
  refine ⟨fun hlt => ?_, fun heq => ?_, fun hgt => ?_⟩
  · have hmin : min M.b (2 * (1 - M.b)) = M.b := min_eq_left (by linarith)
    simpa [hmin] using hm
  · have hmin : min M.b (2 * (1 - M.b)) = 2 / 3 := by rw [heq]; norm_num
    simpa [hmin] using hm
  · have hmin : min M.b (2 * (1 - M.b)) = 2 * (1 - M.b) := min_eq_right (by linarith)
    simpa [hmin] using hm

end

end FrontierRL.SuccessorCE437

namespace FrontierRL.SuccessorCE437.Certificate

open FrontierRL.SuccessorCE437

def structuralClassification : Prop :=
  (∀ {nX nA : ℕ} (M : TabularInstance nX nA),
    bellmanOp M (muStar M) = muStar M ∧
    (∀ μ : DistMat nX nA, bellmanOp M μ = μ → μ = muStar M) ∧
    (HasZeroTarget M ↔ ∃ r : Row nX nA, ∃ z : Fin nX, ∀ t : ℕ, Pstep M t r z = 0) ∧
    (∀ r r' : Row nX nA, 0 < Q M r r' → suppSet M r' ⊆ suppSet M r) ∧
    (¬ HasBackupVariance M ↔ ∀ r : Row nX nA, DetOneStepToAbsorbing M r) ∧
    ((¬ HasZeroTarget M ∧ ¬ HasBackupVariance M) ↔ nX = 1)) ∧
  (∀ {nX nA : ℕ} (M₁ M₂ : TabularInstance nX nA), M₁.P = M₂.P → M₁.π = M₂.π →
    (HasZeroTarget M₁ ↔ HasZeroTarget M₂) ∧ (HasBackupVariance M₁ ↔ HasBackupVariance M₂))

theorem checkedStructuralClassification : structuralClassification := by
  refine ⟨fun M => ⟨muStar_bellman M, bellmanOp_unique M, HasZeroTarget_iff_unreachable M,
    fun r r' hQ => support_mono M hQ, not_HasBackupVariance_iff M,
    not_Z_and_not_V_iff_card_one M⟩,
    fun M₁ M₂ hP hπ => ⟨HasZeroTarget_gamma_indep M₁ M₂ hP hπ,
      HasBackupVariance_gamma_indep M₁ M₂ hP hπ⟩⟩

def highProbLocalization : Prop :=
  ∀ {nX nA : ℕ} (M : TabularInstance nX nA) (δ : ℝ), 0 < δ →
    (∃ (k₀ : ℕ) (c₁ c₂ : ℝ), 16 ≤ k₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ k ≥ k₀, probAt M k (BadLocEvent M δ k) ≤
        Real.exp (-c₁ * (Real.log (k : ℝ)) ^ 2) + 2 * Real.exp (-c₂ * (k : ℝ) ^ (2 * M.b - 1))) ∧
    IsSuperPolySmall (fun k => probAt M k (BadLocEvent M δ k))

theorem checkedHighProbLocalization : highProbLocalization :=
  fun M _ hδ => ⟨high_prob_localization M hδ, high_prob_localization_superPolySmall M hδ⟩

def zeroEntryExactRate : Prop :=
  ∀ {nX nA : ℕ} (M : TabularInstance nX nA),
    (∀ r : Row nX nA, (zeroSet M r).Nonempty →
      (∃ c_lb : ℝ, 0 < c_lb ∧ ∀ k : ℕ, c_lb / (1 + Gamma M k) ^ 2 ≤ rowZeroErr M r k) ∧
      IsTheta (rowZeroErr M r) (fun k => (k : ℝ) ^ (-(2 * (1 - M.b))))) ∧
    (HasZeroTarget M → IsTheta (zeroErr M) (fun k => (k : ℝ) ^ (-(2 * (1 - M.b)))))

theorem checkedZeroEntryExactRate : zeroEntryExactRate :=
  fun M => ⟨fun r hZ => ⟨boundary_lower_bound M r hZ, rowZeroErr_isTheta M r hZ⟩,
    zeroErr_isTheta M⟩

def interiorAndVarianceBounds : Prop :=
  ∀ {nX nA : ℕ} (M : TabularInstance nX nA),
    IsBigO (totalErr M) (upperRate M) ∧
    (HasBackupVariance M → (¬ HasZeroTarget M ∨ M.b ≤ 2 / 3) →
      IsBigOmega (totalErr M) (fun k => (k : ℝ) ^ (-M.b)))

theorem checkedInteriorAndVarianceBounds : interiorAndVarianceBounds :=
  fun M => ⟨universal_upper_bound M, variance_lower_bound M⟩

def sharpFourRegimeRates : Prop :=
  ∀ {nX nA : ℕ} (M : TabularInstance nX nA),
    ((¬ HasZeroTarget M ∧ ¬ HasBackupVariance M) → ∀ k : ℕ, totalErr M k = 0) ∧
    ((¬ HasZeroTarget M ∧ HasBackupVariance M) →
      IsTheta (totalErr M) (fun k => (k : ℝ) ^ (-M.b))) ∧
    ((HasZeroTarget M ∧ ¬ HasBackupVariance M) →
      IsTheta (totalErr M) (fun k => (k : ℝ) ^ (-(2 * (1 - M.b))))) ∧
    ((HasZeroTarget M ∧ HasBackupVariance M) →
      IsTheta (totalErr M) (fun k => (k : ℝ) ^ (-min M.b (2 * (1 - M.b)))) ∧
      (M.b < 2 / 3 → IsTheta (totalErr M) (fun k => (k : ℝ) ^ (-M.b))) ∧
      (M.b = 2 / 3 → IsTheta (totalErr M) (fun k => (k : ℝ) ^ (-(2 / 3 : ℝ)))) ∧
      (2 / 3 < M.b → IsTheta (totalErr M) (fun k => (k : ℝ) ^ (-(2 * (1 - M.b)))))) ∧
    (HasZeroTarget M →
      IsTheta (zeroErr M) (fun k => (k : ℝ) ^ (-(2 * (1 - M.b)))) ∧
      ∀ r : Row nX nA, (zeroSet M r).Nonempty →
        IsTheta (rowZeroErr M r) (fun k => (k : ℝ) ^ (-(2 * (1 - M.b)))))

theorem checkedSharpFourRegimeRates : sharpFourRegimeRates :=
  fun M => ⟨regime1_trivial M, regime2_interior M, regime3_boundary_det M,
    fun h4 => ⟨regime4_mixed M h4, (regime4_mixed_piecewise M h4).1,
      (regime4_mixed_piecewise M h4).2.1, (regime4_mixed_piecewise M h4).2.2⟩,
    fun hZ => ⟨zeroErr_isTheta M hZ, fun r hr => rowZeroErr_isTheta M r hr⟩⟩

end FrontierRL.SuccessorCE437.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.SuccessorCE437.Certificate.structuralClassification := FrontierRL.SuccessorCE437.Certificate.checkedStructuralClassification
#print axioms FrontierRL.SuccessorCE437.Certificate.checkedStructuralClassification
example : FrontierRL.SuccessorCE437.Certificate.highProbLocalization := FrontierRL.SuccessorCE437.Certificate.checkedHighProbLocalization
#print axioms FrontierRL.SuccessorCE437.Certificate.checkedHighProbLocalization
example : FrontierRL.SuccessorCE437.Certificate.zeroEntryExactRate := FrontierRL.SuccessorCE437.Certificate.checkedZeroEntryExactRate
#print axioms FrontierRL.SuccessorCE437.Certificate.checkedZeroEntryExactRate
example : FrontierRL.SuccessorCE437.Certificate.interiorAndVarianceBounds := FrontierRL.SuccessorCE437.Certificate.checkedInteriorAndVarianceBounds
#print axioms FrontierRL.SuccessorCE437.Certificate.checkedInteriorAndVarianceBounds
example : FrontierRL.SuccessorCE437.Certificate.sharpFourRegimeRates := FrontierRL.SuccessorCE437.Certificate.checkedSharpFourRegimeRates
#print axioms FrontierRL.SuccessorCE437.Certificate.checkedSharpFourRegimeRates

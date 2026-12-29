import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace budgets for adaptive matrix prediction

An account is given in its own eigenbasis. The entries of an overlap
table are squared absolute inner products between basis vectors. Only
the row and column identities are used. The matrix trace exponential
inequality is an explicit input, as are the spectral representations
of traces. Individual bases may change at every update.
-/

open Finset
namespace DensityGames
noncomputable section

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Table (d k : ℕ) := Fin d → Vec k

def mass {d : ℕ} (p : Vec d) := ∑ i, p i

def mean {d : ℕ} (p x : Vec d) := ∑ i, p i * x i

def second {d : ℕ} (p x : Vec d) := ∑ i, p i * x i ^ 2

structure Prob {d : ℕ} (p : Vec d) : Prop where
  nn : ∀ i, 0 ≤ p i
  unit : mass p = 1

structure Overlap {d : ℕ} (B : Table d d) : Prop where
  row : ∀ i, Prob (B i)
  col : ∀ j, ∑ i, B i j = 1

def mix {d k : ℕ} (p : Vec d) (B : Table d k) : Vec k :=
  fun j => ∑ i, p i * B i j

def sum_quotient_stmt : Prop :=
  ∀ {d} (v : Vec d) (b : ℝ), (∑ i, v i) / b = ∑ i, v i / b

theorem sum_quotient : sum_quotient_stmt := by
  intro d v b
  simp only [div_eq_mul_inv, Finset.sum_mul]

def mix_pair_stmt : Prop :=
  ∀ {d k : ℕ} (p : Vec d) (B : Table d k) (x : Vec k),
    mean (mix p B) x = mean p (fun i => mean (B i) x)

theorem mix_pair : mix_pair_stmt := by
  intro d k p B x
  simp only [mean, mix, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

def mix_mass_stmt : Prop :=
  ∀ {d k : ℕ} {p : Vec d} {B : Table d k},
    (∀ i, Prob (B i)) → mass (mix p B) = mass p

theorem mix_mass : mix_mass_stmt := by
  intro d k p B h
  unfold mass mix
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, show ∑ j, B i j = 1 from (h i).unit, mul_one]

def mix_nn_stmt : Prop :=
  ∀ {d k : ℕ} {p : Vec d} {B : Table d k},
    (∀ i, 0 ≤ p i) → (∀ i, Prob (B i)) → ∀ j, 0 ≤ mix p B j

theorem mix_nn : mix_nn_stmt := by
  intro d k p B hp hb j
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) ((hb i).nn j)

def rotate_stmt : Prop :=
  ∀ {d : ℕ} {p : Vec d} {B : Table d d}, Prob p → Overlap B → Prob (mix p B)

theorem rotate : rotate_stmt := by
  intro d p B hp hb
  exact ⟨mix_nn hp.nn hb.row, (mix_mass hb.row).trans hp.unit⟩

def centered_loss_stmt : Prop :=
  ∀ {d : ℕ} {p : Vec d} (x : Vec d) (a : ℝ),
    mean p (fun i => a - x i) = mass p * a - mean p x

theorem centered_loss : centered_loss_stmt := by
  intro d p x a
  simp only [mass, mean, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

def variance_identity_stmt : Prop :=
  ∀ {d : ℕ} {p : Vec d} (x : Vec d) (a : ℝ), Prob p →
    (∑ i, p i * (x i - a)^2) = second p x - 2*a*mean p x + a^2

theorem variance_identity : variance_identity_stmt := by
  intro d p x a hp
  have h : ∑ i, p i * a^2 = a^2 := by
    rw [← Finset.sum_mul, show ∑ i, p i = 1 from hp.unit, one_mul]
  calc
    _ = ∑ i, (p i * (x i)^2 - 2*a*(p i * x i) + p i * a^2) := by
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h]
      rfl

def jensen_square_stmt : Prop :=
  ∀ {d : ℕ} {p : Vec d} (x : Vec d), Prob p → mean p x ^ 2 ≤ second p x

theorem jensen_square : jensen_square_stmt := by
  intro d p x hp
  have h : 0 ≤ ∑ i, p i * (x i - mean p x)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp.nn i) (sq_nonneg _)
  rw [variance_identity x _ hp] at h
  linarith

def bounded_second_stmt : Prop :=
  ∀ {d : ℕ} {p x : Vec d} {b : ℝ}, Prob p → (∀ i, |x i| ≤ b) → second p x ≤ b^2

theorem bounded_second : bounded_second_stmt := by
  intro d p x b hp hx
  calc
    _ ≤ ∑ i, p i * b^2 := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp.nn i)
      exact sq_le_sq.mpr ((hx i).trans (le_abs_self _))
    _ = _ := by
      rw [← Finset.sum_mul, show ∑ i, p i = 1 from hp.unit, one_mul]

/- The scalar inequality is proved on the entire half-line x ≥ -b. -/

def corr (b : ℝ) := 1 / (2 * (1 - b))

def slack (b x : ℝ) := Real.log (1+x) - x + corr b * x^2

def slope (b x : ℝ) := x * (x+b) / ((1+x)*(1-b))

def correction_bounds_stmt : Prop :=
  ∀ {b : ℝ}, 0 ≤ b → b ≤ 1/2 → 1/2 ≤ corr b ∧ corr b ≤ 1

theorem correction_bounds : correction_bounds_stmt := by
  intro b hb hu
  have hp : 0 < 2 * (1-b) := by linarith
  unfold corr
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith

def derivative_stmt : Prop :=
  ∀ {b x : ℝ}, b ≤ 1/2 → -b ≤ x → HasDerivAt (slack b) (slope b x) x

theorem derivative : derivative_stmt := by
  intro b x hb hx
  have hp : 0 < 1+x := by linarith
  have hq : 0 < 1-b := by linarith
  have i := hasDerivAt_id' (𝕜 := ℝ) x
  have h := (((i.const_add (1 : ℝ)).log hp.ne').sub i).add ((i.pow 2).const_mul (corr b))
  unfold slack slope
  convert h using 1
  unfold corr
  norm_num
  field_simp
  ring

def negative_half_stmt : Prop :=
  ∀ {b x : ℝ}, b ≤ 1/2 → -b ≤ x → x ≤ 0 → slack b 0 ≤ slack b x

theorem negative_half : negative_half_stmt := by
  intro b x hb hx h0
  have hd : ∀ y ∈ Set.Icc (-b) (0 : ℝ), HasDerivAt (slack b) (slope b y) y :=
    fun _ h => derivative hb h.1
  have ha : AntitoneOn (slack b) (Set.Icc (-b) 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := slope b) (convex_Icc _ _)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    obtain ⟨hl, hu⟩ := Set.mem_Icc.mp (interior_subset hy)
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hu (by linarith))
      (mul_nonneg (by linarith) (by linarith))
  exact ha ⟨hx, h0⟩ ⟨hx.trans h0, le_rfl⟩ h0

def positive_half_stmt : Prop :=
  ∀ {b x : ℝ}, 0 ≤ b → b ≤ 1/2 → 0 ≤ x → slack b 0 ≤ slack b x

theorem positive_half : positive_half_stmt := by
  intro b x hn hb hx
  have hd : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt (slack b) (slope b y) y :=
    fun _ h => derivative hb ((neg_nonpos.mpr hn).trans h)
  have ha : MonotoneOn (slack b) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := slope b) (convex_Ici _)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have hl : 0 ≤ y := interior_subset hy
    exact div_nonneg (mul_nonneg hl (add_nonneg hl hn))
      (mul_nonneg (by linarith) (by linarith))
  exact ha (Set.mem_Ici.mpr le_rfl) hx hx

def scalar_log_stmt : Prop :=
  ∀ {b x : ℝ}, 0 ≤ b → b ≤ 1/2 → -b ≤ x →
    x - corr b * x^2 ≤ Real.log (1+x)

theorem scalar_log : scalar_log_stmt := by
  intro b x hn hb hx
  have h : slack b 0 ≤ slack b x := by
    rcases le_total x 0 with h | h
    · exact negative_half hb hx h
    · exact positive_half hn hb h
  have hz : slack b 0 = 0 := by simp [slack]
  rw [hz] at h
  unfold slack at h
  linarith

def polynomial (η b x : ℝ) := η * x - corr b * (η * x)^2

def gain (η b : ℝ) (exactLog : Bool) (x : ℝ) :=
  if exactLog then Real.log (1 + η * x) else polynomial η b x

def gain_sandwich_stmt : Prop :=
  ∀ {η b x : ℝ} (mode : Bool), 0 ≤ b → b ≤ 1/2 → -b ≤ η*x →
    polynomial η b x ≤ gain η b mode x ∧ Real.exp (gain η b mode x) ≤ 1 + η*x

theorem gain_sandwich : gain_sandwich_stmt := by
  intro η b x mode hn hb hx
  have h : polynomial η b x ≤ Real.log (1 + η*x) := scalar_log hn hb hx
  have hp : 0 < 1 + η*x := by linarith
  have hr : Real.exp (polynomial η b x) ≤ 1 + η*x :=
    (Real.exp_le_exp.mpr h).trans_eq (Real.exp_log hp)
  cases mode
  · exact ⟨le_rfl, hr⟩
  · exact ⟨h, (Real.exp_log hp).le⟩

/- Relative entropy via the two eigenbases. Zero eigenvalues of the
comparator contribute zero even though the other spectrum is positive. -/

def logPair {d : ℕ} (u z : Vec d) (B : Table d d) :=
  mean (mix u B) (fun j => Real.log (z j))

def negH {d : ℕ} (u : Vec d) := mean u (fun i => Real.log (u i))

def divergence {d : ℕ} (u z : Vec d) (B : Table d d) := negH u - logPair u z B

def scalar_gibbs_stmt : Prop :=
  ∀ {p q : ℝ}, 0 ≤ p → 0 < q → p * (Real.log q - Real.log p) ≤ q - p

theorem scalar_gibbs : scalar_gibbs_stmt := by
  intro p q hp hq
  rcases hp.eq_or_lt with rfl | hp
  · simpa using hq.le
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h
  apply (mul_le_mul_of_nonneg_left h hp.le).trans
  rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one]

def weight_column_stmt : Prop :=
  ∀ {d : ℕ} {B : Table d d}, Overlap B → ∀ z : Vec d,
    (∑ i, ∑ j, B i j * z j) = mass z

theorem weight_column : weight_column_stmt := by
  intro d B h z
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, h.col j, one_mul]

def weight_row_stmt : Prop :=
  ∀ {d : ℕ} {B : Table d d}, Overlap B → ∀ z : Vec d,
    (∑ i, ∑ j, B i j * z i) = mass z

theorem weight_row : weight_row_stmt := by
  intro d B h z
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Finset.sum_mul, show ∑ j, B i j = 1 from (h.row i).unit, one_mul]

def klein_stmt : Prop :=
  ∀ {d : ℕ} {u z : Vec d} {B : Table d d},
    (∀ i, 0 ≤ u i) → (∀ j, 0 < z j) → Overlap B →
    logPair u z B - negH u ≤ mass z - mass u

theorem klein : klein_stmt := by
  intro d u z B hu hz h
  calc
    _ = ∑ i, ∑ j, B i j * (u i * (Real.log (z j) - Real.log (u i))) := by
      unfold logPair negH
      rw [mix_pair]
      change (∑ i, u i * mean (B i) (fun j => Real.log (z j))) -
        (∑ i, u i * Real.log (u i)) = _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mean, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [← Finset.sum_mul, show ∑ j, B i j = 1 from (h.row i).unit, one_mul]
      refine congrArg (fun r => r - u i * Real.log (u i)) ?_
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ i, ∑ j, B i j * (z j - u i) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left (scalar_gibbs (hu i) (hz j)) ((h.row i).nn j)
    _ = _ := by
      simp only [mul_sub, Finset.sum_sub_distrib, weight_column h z, weight_row h u]

def entropy_nn_stmt : Prop :=
  ∀ {d : ℕ} {u z : Vec d} {B : Table d d},
    Prob u → Prob z → (∀ j, 0 < z j) → Overlap B → 0 ≤ divergence u z B

theorem entropy_nn : entropy_nn_stmt := by
  intro d u z B hu hp hz h
  unfold divergence
  linarith [klein hu.nn hz h, hu.unit, hp.unit]

def log_scale_stmt : Prop :=
  ∀ {d : ℕ} {u z : Vec d} {B : Table d d} {c : ℝ},
    Prob u → (∀ j, 0 < z j) → Overlap B → 0 < c →
    logPair u (fun j => z j / c) B = logPair u z B - Real.log c

theorem log_scale : log_scale_stmt := by
  intro d u z B c hu hz hb hc
  have hw : ∑ i, mix u B i = 1 := (rotate hu hb).unit
  simp only [logPair, mean, Real.log_div (hz _).ne' hc.ne', mul_sub,
    Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hw, one_mul]

def gibbs_stmt : Prop :=
  ∀ {d : ℕ} {u z : Vec d} {B : Table d d} {c : ℝ},
    Prob u → (∀ j, 0 < z j) → Overlap B → 0 < c → mass z ≤ c →
    logPair u z B - negH u ≤ Real.log c

theorem gibbs : gibbs_stmt := by
  intro d u z B c hu hz hb hc hm
  have hg := klein hu.nn (fun j => div_pos (hz j) hc) hb
  rw [log_scale hu hz hb hc, hu.unit] at hg
  have hk : mass (fun j => z j / c) ≤ 1 := by
    unfold mass
    rw [← sum_quotient]
    exact (div_le_one hc).mpr hm
  linarith

/- One trace bound per account followed by exact centering. -/

def merged {k d : ℕ} (r : Vec k) (q : Table k d) : Vec d :=
  fun j => ∑ i, r i * q i j

def normed {d : ℕ} (a : Vec d) : Vec d := fun j => a j / mass a

def quote {d : ℕ} (a l : Vec d) := mean a l / mass a

def excess {d : ℕ} (a l : Vec d) : Vec d := fun j => quote a l - l j

def prediction_stmt : Prop :=
  ∀ {d : ℕ} {a : Vec d} (l : Vec d), (∀ j, 0 ≤ a j) → 0 < mass a →
    Prob (normed a) ∧ mean (normed a) l = quote a l ∧ mean a (excess a l) = 0

theorem prediction : prediction_stmt := by
  intro d a l ha hm
  refine ⟨⟨fun j => div_nonneg (ha j) hm.le, ?_⟩, ?_, ?_⟩
  · change (∑ i, a i / mass a) = 1
    rw [← sum_quotient]
    exact div_self hm.ne'
  · unfold mean normed quote
    have hdiv : ∀ (v : Vec d) (b : ℝ), (∑ i, v i) / b = ∑ i, v i / b := fun v b => sum_quotient v b
    simp only [mean, div_mul_eq_mul_div, hdiv]
  · unfold excess
    rw [centered_loss]
    unfold quote
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hm.ne')

def merge_mass_stmt : Prop :=
  ∀ {k d : ℕ} (r : Vec k) (q : Table k d), mass (merged r q) = ∑ i, r i * mass (q i)

theorem merge_mass : merge_mass_stmt := by
  intro k d r q
  unfold mass merged
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

def weighted_prob_stmt : Prop :=
  ∀ {k d : ℕ} {r : Vec k} {q : Table k d} (l : Vec d),
    (∀ i, 0 ≤ r i) → (∀ i j, 0 ≤ q i j) → (∃ i, 0 < r i ∧ 0 < mass (q i)) →
    Prob (normed (merged r q)) ∧ mean (merged r q) (excess (merged r q) l) = 0

theorem weighted_prob : weighted_prob_stmt := by
  intro k d r q l hr hq hp
  have nn : ∀ j, 0 ≤ merged r q j :=
    fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (hq i j)
  have pos : 0 < mass (merged r q) := by
    rw [merge_mass]
    obtain ⟨i, hi, hw⟩ := hp
    exact Finset.sum_pos'
      (fun u _ => mul_nonneg (hr u) (Finset.sum_nonneg fun j _ => hq u j))
      ⟨i, Finset.mem_univ i, mul_pos hi hw⟩
  exact ⟨(prediction l nn pos).1, (prediction l nn pos).2.2⟩

def trace_majorant_stmt : Prop :=
  ∀ {d : ℕ} {q x : Vec d} {r b : ℝ} (mode : Bool),
    (∀ j, 0 ≤ q j) → 0 ≤ b → b ≤ 1/2 → (∀ j, -b ≤ r * x j) →
    mean q (fun j => Real.exp (gain r b mode (x j))) ≤ mass q + r * mean q x

theorem trace_majorant : trace_majorant_stmt := by
  intro d q x r b mode hq hb hu hx
  calc
    _ ≤ ∑ j, q j * (1 + r * x j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left (gain_sandwich mode hb hu (hx j)).2 (hq j)
    _ = ∑ j, (q j + r * (q j * x j)) := Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl

def TraceInput {d : ℕ} (z x : Vec d) (B : Table d d) (r b : ℝ)
    (mode : Bool) (next : ℝ) : Prop :=
  next ≤ mean z (fun i => mean (B i) (fun j => Real.exp (gain r b mode (x j))))

def account_step_stmt : Prop :=
  ∀ {d : ℕ} {z x : Vec d} {B : Table d d} {r b h : ℝ} {mode : Bool},
    (∀ i, 0 ≤ z i) → Overlap B → 0 ≤ b → b ≤ 1/2 → (∀ j, -b ≤ r * x j) →
    TraceInput z x B r b mode h → h ≤ mass z + r * mean (mix z B) x

theorem account_step : account_step_stmt := by
  intro d z x B r b h mode hz hb hn hu hx ht
  unfold TraceInput at ht
  rw [← mix_pair] at ht
  have ha := ht.trans (trace_majorant mode (mix_nn hz hb.row) hn hu hx)
  rw [mix_mass hb.row] at ha
  exact ha

def ledger_sum_stmt : Prop :=
  ∀ {d k : ℕ} {r old after : Vec k} {q : Table k d} {x : Vec d},
    (∀ i, after i ≤ old i + r i * mean (q i) x) →
    mass after ≤ mass old + mean (merged r q) x

theorem ledger_sum : ledger_sum_stmt := by
  intro d k r old after q x h
  change mass after ≤ mass old + mean (mix r q) x
  rw [mix_pair]
  unfold mass mean
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h i

def round_mass_stmt : Prop :=
  ∀ {d k : ℕ} {r b after : Vec k} {z : Table k d} {B : Fin k → Table d d}
    {l : Vec d} {mode : Fin k → Bool},
    (∀ i j, 0 ≤ z i j) → (∀ i, Overlap (B i)) → (∀ i, 0 ≤ r i) →
    (∃ i, 0 < r i ∧ 0 < mass (z i)) → (∀ i, 0 ≤ b i) → (∀ i, b i ≤ 1/2) →
    let q := fun i => mix (z i) (B i)
    let x := excess (merged r q) l
    (∀ i j, -b i ≤ r i * x j) →
    (∀ i, TraceInput (z i) x (B i) (r i) (b i) (mode i) (after i)) →
    mass after ≤ ∑ i, mass (z i)

theorem round_mass : round_mass_stmt := by
  intro d k r b after z B l mode hz hb hr hp hn hu q x hx ht
  have hq : ∀ i j, 0 ≤ q i j := fun i => mix_nn (hz i) (hb i).row
  have he : ∃ i, 0 < r i ∧ 0 < mass (q i) := by
    obtain ⟨i, hi, hi'⟩ := hp
    exact ⟨i, hi, hi'.trans_eq (mix_mass (hb i).row).symm⟩
  have hc : mean (merged r q) x = 0 := (weighted_prob l hr hq he).2
  have ha : mass after ≤ mass (fun i => mass (z i)) + mean (merged r q) x :=
    ledger_sum fun i => account_step (hz i) (hb i) (hn i) (hu i) (hx i) (ht i)
  rw [hc, add_zero] at ha
  exact ha

/- A comparator can have its own spectral coordinates at every step. -/

def charge {d : ℕ} (η b : ℝ) (p x : Vec d) :=
  η * mean p x - η^2 * (corr b * second p x)

def gain_floor_stmt : Prop :=
  ∀ {d : ℕ} {p x : Vec d} {η b : ℝ} (mode : Bool),
    Prob p → 0 ≤ b → b ≤ 1/2 → (∀ j, -b ≤ η * x j) →
    charge η b p x ≤ mean p (fun j => gain η b mode (x j))

theorem gain_floor : gain_floor_stmt := by
  intro d p x η b mode hp hn hu hx
  calc
    _ = ∑ j, p j * polynomial η b (x j) := by
      unfold charge mean second polynomial
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (gain_sandwich mode hn hu (hx j)).1 (hp.nn j)

def complete_score_stmt : Prop :=
  ∀ {T d : ℕ} (p x : Table T d) (η : ℝ) (b : Vec T),
    ∑ t, charge η (b t) (p t) (x t) =
    η * (∑ t, mean (p t) (x t)) - η^2 * ∑ t, corr (b t) * second (p t) (x t)

theorem complete_score : complete_score_stmt := by
  intro T d p x η b
  simp only [charge, Finset.sum_sub_distrib, Finset.mul_sum]

def StepScore {d : ℕ} (p x : Vec d) (η b : ℝ) (mode : Bool) :=
  mean p (fun j => gain η b mode (x j))

def Accumulated {d T : ℕ} (u π z : Vec d) (P F : Table d d) (B : Fin T → Table d d)
    (x : Table T d) (η init discount : ℝ) (b : Vec T) (mode : Fin T → Bool) : Prop :=
  logPair u z F =
    logPair u π P + Real.log init + Real.log discount +
    ∑ t, StepScore (mix u (B t)) (x t) η (b t) (mode t)

def telescope_stmt : Prop :=
  ∀ {T : ℕ} (s : Fin (T+1) → ℝ) (a : Vec T),
    (∀ t : Fin T, s t.succ = s t.castSucc + a t) →
    s (Fin.last T) = s 0 + ∑ t, a t

theorem telescope : telescope_stmt := by
  intro T s a h
  induction T with
  | zero => simp [Fin.last]
  | succ T ih =>
    have h' := ih (fun i => s i.castSucc) (fun i => a i.castSucc)
      (fun i => h i.castSucc)
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    change s (Fin.last T).succ = s 0 + (∑ i : Fin T, a i.castSucc) + a (Fin.last T)
    exact (h (Fin.last T)).trans (congrArg (· + a (Fin.last T)) h')

def mass_from_increments_stmt : Prop :=
  ∀ {T : ℕ} (s : Fin (T+1) → ℝ) (a : Vec T),
    (∀ t : Fin T, s t.succ ≤ s t.castSucc + a t) →
    s (Fin.last T) ≤ s 0 + ∑ t, a t

theorem mass_from_increments : mass_from_increments_stmt := by
  intro T s a h
  let inc := fun t : Fin T => s t.succ - s t.castSucc
  have he : ∀ t : Fin T, s t.succ = s t.castSucc + inc t := by
    intro t
    unfold inc
    ring
  rw [telescope s inc he]
  refine add_le_add le_rfl (Finset.sum_le_sum ?_)
  intro t _
  exact sub_le_iff_le_add'.mpr (h t)

def from_steps_stmt : Prop :=
  ∀ {d T : ℕ} {u π z : Vec d} {P F : Table d d} {B : Fin T → Table d d}
    {x : Table T d} {η init discount : ℝ} {b : Vec T} {mode : Fin T → Bool}
    (s : Fin (T+1) → ℝ) (a : Vec T),
    s 0 = logPair u π P + Real.log init → s (Fin.last T) = logPair u z F →
    (∑ t, a t) = Real.log discount →
    (∀ t : Fin T, s t.succ = s t.castSucc + (a t + StepScore (mix u (B t)) (x t) η (b t) (mode t))) →
    Accumulated u π z P F B x η init discount b mode

theorem from_steps : from_steps_stmt := by
  intro d T u π z P F B x η init discount b mode s a h0 hf ha hs
  unfold Accumulated
  rw [← hf, telescope s _ hs, h0, Finset.sum_add_distrib, ha, ← add_assoc]

def wealth_budget_stmt : Prop :=
  ∀ {d T : ℕ} {u π z : Vec d} {P F : Table d d} {B : Fin T → Table d d}
    {x : Table T d} {η init discount c : ℝ} {b : Vec T} {mode : Fin T → Bool},
    Prob u → Prob π → (∀ j, 0 < π j) → Overlap P →
    (∀ j, 0 < z j) → Overlap F → 0 < c → mass z ≤ c →
    0 < η → 0 < init → 0 < discount → (∀ t, Overlap (B t)) →
    (∀ t, 0 ≤ b t) → (∀ t, b t ≤ 1/2) → (∀ t j, -b t ≤ η * x t j) →
    Accumulated u π z P F B x η init discount b mode →
    divergence u π P ≥ 0 ∧
    (∑ t, mean (mix u (B t)) (x t)) ≤
    (divergence u π P + Real.log (c / (init * discount))) / η +
    η * ∑ t, corr (b t) * second (mix u (B t)) (x t)

theorem wealth_budget : wealth_budget_stmt := by
  intro d T u π z P F B x η init discount c b mode hu hπ hpos hp hz hf hc hm
    hr hi hd hb hn hq hx hs
  refine ⟨entropy_nn hu hπ hpos hp, ?_⟩
  have hsum : (∑ t, charge η (b t) (mix u (B t)) (x t)) ≤
      ∑ t, StepScore (mix u (B t)) (x t) η (b t) (mode t) :=
    Finset.sum_le_sum fun t _ => gain_floor (mode t) (rotate hu (hb t)) (hn t) (hq t) (hx t)
  let p := fun t => mix u (B t)
  rw [show (∑ t, charge η (b t) (mix u (B t)) (x t)) =
    η * (∑ t, mean (mix u (B t)) (x t)) - η^2 * ∑ t, corr (b t) * second (mix u (B t)) (x t)
    from complete_score p x η b] at hsum
  have h := gibbs hu hz hf hc hm
  unfold Accumulated at hs
  unfold divergence
  rw [Real.log_div hc.ne' (mul_pos hi hd).ne', Real.log_mul hi.ne' hd.ne',
      ← sub_le_iff_le_add, le_div_iff₀ hr]
  linarith

/- Delayed entries, clipping and discounting. -/

def blockWeight (k : ℝ) := 1 / (k * (k+1))

def partial_weight_stmt : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range n, blockWeight ((k : ℝ)+1) = 1 - 1 / ((n : ℝ)+1)

theorem partial_weight : partial_weight_stmt := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    unfold blockWeight
    have h : 0 < (n : ℝ) + 1 := by positivity
    have h' : 0 < (n : ℝ) + 1 + 1 := by positivity
    field_simp
    ring

def delayed_price_stmt : Prop :=
  ∀ {η R R₀ V V₀ D a : ℝ}, 0 < η → η ≤ 1/2 → V₀ ≤ V →
    η * (R - R₀) ≤ 1 → R₀ ≤ (D + a) / η + η * (corr η * V₀) →
    R ≤ (D + a + 1) / η + corr η * η * V

theorem delayed_price : delayed_price_stmt := by
  intro η R R₀ V V₀ D a hη hu hv hl h
  have hc : 0 ≤ corr η := by linarith [(correction_bounds hη.le hu).1]
  have hv' := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ corr η * η ^ 2 from mul_nonneg hc (sq_nonneg η))
  rw [← sub_le_iff_le_add, le_div_iff₀ hη] at h ⊢
  linarith

def delay_cost_stmt : Prop :=
  ∀ {s r m : ℝ}, 0 < s → 0 ≤ r → r ≤ 1/(2*s) → m ≤ s → r*m ≤ 1/2

theorem delay_cost : delay_cost_stmt := by
  intro s r m hs hr hu hm
  rw [le_div_iff₀ (by positivity : 0 < 2*s)] at hu
  linarith [mul_le_mul_of_nonneg_left hm hr]

def mesh_round_stmt : Prop :=
  ∀ {g k i lam : ℝ}, 0 < g → 0 < k → 0 ≤ i → 0 < lam →
    lam * (1 + i/k) ≤ g → g ≤ lam * (1 + (i+1)/k) →
    lam ≤ g / (1 + i/k) ∧ g / (1 + i/k) ≤ lam * (1 + 1/k)

theorem mesh_round : mesh_round_stmt := by
  intro g k i lam hg hk hi hl h0 h1
  have hq : 0 < 1 + i/k := by positivity
  refine ⟨(le_div_iff₀ hq).mpr h0, (div_le_iff₀ hq).mpr (h1.trans ?_)⟩
  rw [mul_assoc lam (1 + 1/k)]
  apply mul_le_mul_of_nonneg_left _ hl.le
  rw [add_div]
  nlinarith [mul_nonneg (div_nonneg hi hk.le) (div_nonneg (by norm_num : (0:ℝ) ≤ 1) hk.le)]

def balanced_price_stmt : Prop :=
  ∀ {η lam b A V : ℝ}, 0 < lam → 0 < η → lam ≤ η → η ≤ b * lam →
    η ≤ 1/2 → 0 ≤ V → 2 * A = lam^2 * V →
    A/η + corr η*η*V ≤ (1/2 + b * corr η) * lam * V

theorem balanced_price : balanced_price_stmt := by
  intro η lam b A V hl he hle hm hu hv h
  have hb : 0 ≤ corr η := by linarith [(correction_bounds he.le hu).1]
  have hA : 0 ≤ A := by linarith [mul_nonneg (sq_nonneg lam) hv]
  have h1 : A/η ≤ lam*V/2 := by
    apply (div_le_div_of_nonneg_left hA hl hle).trans
    rw [div_le_iff₀ hl]
    linarith
  have h2 := mul_le_mul_of_nonneg_right hm (mul_nonneg hb hv)
  linarith

def dilute_stmt : Prop :=
  ∀ {w f : ℝ}, 0 ≤ w → w ≤ 1 → 0 ≤ f → f ≤ 1 →
    0 ≤ (1-f) * w + f ∧ (1-f) * w + f ≤ 1

theorem dilute : dilute_stmt := by
  intro w f hw hu hf hh
  have h := sub_nonneg.mpr hh
  exact ⟨add_nonneg (mul_nonneg h hw) hf, by linarith [mul_nonneg h (sub_nonneg.mpr hu)]⟩

def dilute_log_stmt : Prop :=
  ∀ {f : ℝ}, 0 ≤ f → f ≤ 1/2 → -Real.log (1-f) ≤ 2*f

theorem dilute_log : dilute_log_stmt := by
  intro f hf hu
  have ht := scalar_log (b := 1/2) (x := -f) (by norm_num) le_rfl (neg_le_neg hu)
  have hc : corr (1/2) = 1 := by norm_num [corr]
  rw [hc, ← sub_eq_add_neg] at ht
  nlinarith

def discount_cost_stmt : Prop :=
  ∀ {k : ℕ} {f : Vec k}, (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1/2) →
    -(∑ i, Real.log (1-f i)) ≤ 2 * mass f

theorem discount_cost : discount_cost_stmt := by
  intro k f h h'
  unfold mass
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => dilute_log (h i) (h' i)

def clip (prev b : ℝ) := min 1 (prev/b)

def clip_bounds_stmt : Prop :=
  ∀ {b a : ℝ}, 0 ≤ a → 0 < b → 0 ≤ clip a b ∧ clip a b ≤ 1 ∧
    clip a b * b = min b a

theorem clip_bounds : clip_bounds_stmt := by
  intro b a ha hb
  refine ⟨le_min zero_le_one (div_nonneg ha hb.le), min_le_left _ _, ?_⟩
  rcases le_total b a with h | h
  · rw [min_eq_left h, clip, min_eq_left ((one_le_div hb).mpr h), one_mul]
  · rw [min_eq_right h, clip, min_eq_right ((div_le_one hb).mpr h), div_mul_cancel₀ _ hb.ne']

def clip_loss_stmt : Prop :=
  ∀ {b a r : ℝ}, 0 ≤ a → 0 < b → r ≤ b →
    r - clip a b * r ≤ max a b - a

theorem clip_loss : clip_loss_stmt := by
  intro b a r ha hb hr
  have h := clip_bounds ha hb
  have hl := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h.2.1)
  rcases le_total b a with ht | ht
  · rw [max_eq_left ht]
    linarith [h.2.2, min_eq_left ht]
  · rw [max_eq_right ht]
    linarith [h.2.2, min_eq_right ht]

def clip_variance_stmt : Prop :=
  ∀ {d : ℕ} {p x : Vec d} {b a : ℝ}, Prob p → 0 ≤ a → 0 < b →
    second p (fun i => clip a b * x i) ≤ second p x

theorem clip_variance : clip_variance_stmt := by
  intro d p x b a hp ha hb
  obtain ⟨h0, h1, _⟩ := clip_bounds ha hb
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp.nn i)
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)

/- A pure comparator inclined to the loss eigenbasis. The off-diagonal
entry of its rank-one projector is sqrt 3 / 4. The uniform starting
account makes the one-step trace relation exact. -/

def pure : Vec 2 := fun i => if i = 0 then 1 else 0
def flat : Vec 2 := fun _ => 1/2
def tilt : Table 2 2 := fun i j => if i = j then 3/4 else 1/4
def signal : Vec 2 := fun i => if i = 0 then 1/2 else -1/2
def updated : Vec 2 := fun i => if i = 0 then 5/8 else 3/8

def inclined_stmt : Prop :=
  Prob pure ∧ Prob flat ∧ Overlap tilt ∧
  (Real.sqrt 3 / 4)^2 = tilt 0 0 * tilt 0 1 ∧
  (Real.sqrt 3 / 4) * signal 1 ≠ signal 0 * (Real.sqrt 3 / 4)

theorem inclined : inclined_stmt := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 from by norm_num)
  have hp := Real.sqrt_pos.2 (show (0:ℝ) < 3 from by norm_num)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [pure]
  · norm_num [mass, pure, Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num [flat]
  · norm_num [mass, flat, Fin.sum_univ_two]
  · intro i
    constructor
    · intro j
      fin_cases i <;> fin_cases j <;> norm_num [tilt]
    · fin_cases i <;> norm_num [tilt, mass, Fin.sum_univ_two]
  · intro j
    fin_cases j <;> norm_num [tilt, Fin.sum_univ_two]
  · norm_num [tilt, div_pow, hs]
  · norm_num [signal]
    linarith

def strict_variance_stmt : Prop :=
  mean flat signal = 0 ∧ mean (mix pure tilt) signal = 1/4 ∧
  second (mix pure tilt) signal - mean (mix pure tilt) signal ^ 2 = 3/16

theorem strict_variance : strict_variance_stmt := by
  norm_num [strict_variance_stmt, mean, mix, second, pure, flat, signal, tilt, Fin.sum_univ_two]

def one_account_stmt : Prop :=
  mass updated = 1 ∧
    Accumulated pure flat updated tilt tilt (fun _ : Fin 1 => tilt)
      (fun _ => signal) (1/2) 1 1 (fun _ => 1/2) (fun _ => true)

theorem one_account : one_account_stmt := by
  have h : ∀ i, Real.log (updated i) =
      Real.log (flat i) + gain (1/2) (1/2) true (signal i) := by
    intro i
    have hp : 0 < flat i := by fin_cases i <;> norm_num [flat]
    have hs : 0 < 1 + 1/2 * signal i := by fin_cases i <;> norm_num [signal]
    have hz : updated i = flat i * (1 + 1/2 * signal i) := by
      fin_cases i <;> norm_num [flat, updated, signal]
    rw [hz, Real.log_mul hp.ne' hs.ne']
    rfl
  constructor
  · norm_num [mass, updated, Fin.sum_univ_two]
  · unfold Accumulated logPair StepScore mean
    simp only [h, Fin.sum_univ_one, Real.log_one, add_zero, mul_add, Finset.sum_add_distrib]

def attained_budget_stmt : Prop :=
  mean (mix pure tilt) signal ≤
    divergence pure flat tilt / (1/2) + 1/2 * (corr (1/2) * second (mix pure tilt) signal)

theorem attained_budget : attained_budget_stmt := by
  obtain ⟨hu, hp, hb, _⟩ := inclined
  have hπ : ∀ i, 0 < flat i := by intro i; fin_cases i <;> norm_num [flat]
  have hz : ∀ i, 0 < updated i := by intro i; fin_cases i <;> norm_num [updated]
  have he : ∀ (_ : Fin 1) (i : Fin 2), -(1/2) ≤ 1/2 * signal i := by
    intro t i
    fin_cases i <;> norm_num [signal]
  have h := (wealth_budget (c := 1) hu hp hπ hb hz hb zero_lt_one one_account.1.le
    (by norm_num) zero_lt_one zero_lt_one (fun _ => hb) (by intro; norm_num) (fun _ => le_rfl)
    he one_account.2).2
  simpa only [Fin.sum_univ_one, one_mul, div_one, Real.log_one, add_zero] using h

/- Interpolation by the symmetric tensor statistic. The product-vector
hypotheses are first- and second-moment factorizations. No assumption of
independence between observations at different times is used here. -/

def average {m k : ℕ} (Y : Table k m) : Vec m :=
  fun u => (∑ i, Y i u) / (k : ℝ)

def pairMean {m : ℕ} (p x y : Vec m) := ∑ u, p u * (x u * y u)

def average_first_stmt : Prop :=
  ∀ {m k : ℕ} {p : Vec m} {Y : Table k m} {r : ℝ},
    0 < (k : ℝ) → (∀ i, mean p (Y i) = r) → mean p (average Y) = r

theorem average_first : average_first_stmt := by
  intro m k p Y r hk h
  calc
    _ = (∑ i, mean p (Y i)) / (k : ℝ) := by
      have hdiv : ∀ (v : Vec m) (b : ℝ), (∑ i, v i) / b = ∑ i, v i / b := fun v b => sum_quotient v b
      simp only [mean, average, ← mul_div_assoc, ← hdiv, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_comm, mul_div_assoc, div_self hk.ne', mul_one]

def average_square_sum_stmt : Prop :=
  ∀ {m k : ℕ} (p : Vec m) (Y : Table k m),
    second p (average Y) = (∑ i, ∑ j, pairMean p (Y i) (Y j)) / (k : ℝ)^2

theorem average_square_sum : average_square_sum_stmt := by
  intro m k p Y
  have hdiv : ∀ (v : Vec m) (b : ℝ), (∑ i, v i) / b = ∑ i, v i / b := fun v b => sum_quotient v b
  simp only [second, average, pairMean, div_pow, ← mul_div_assoc, ← hdiv]
  congr 1
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm (Y j x) (Y i x)]

def two_moments_stmt : Prop :=
  ∀ {m k : ℕ} {p : Vec m} {Y : Table k m} {r s : ℝ},
    0 < (k : ℝ) → (∀ i, mean p (Y i) = r) → (∀ i, second p (Y i) = s) →
    (∀ i j, i ≠ j → pairMean p (Y i) (Y j) = r^2) →
    mean p (average Y) = r ∧ second p (average Y) = r^2 + (s-r^2)/(k : ℝ)

theorem two_moments : two_moments_stmt := by
  intro m k p Y r s hk h1 h2 hh
  refine ⟨average_first hk h1, ?_⟩
  have hrow (i : Fin k) :
      ∑ j, pairMean p (Y i) (Y j) = (k : ℝ) * r^2 + (s-r^2) := by
    calc
      _ = ∑ j, (r^2 + if j = i then s-r^2 else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · subst j
          rw [if_pos rfl, add_sub_cancel]
          simpa only [second, pairMean, sq] using h2 i
        · rw [if_neg hj, add_zero, hh i j (Ne.symm hj)]
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [average_square_sum]
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

def penalty (θ V v : ℝ) := θ*V + (1-θ)*v

def lifted_variance_stmt : Prop :=
  ∀ {T : ℕ} {V v : Vec T} {k : ℝ},
    (∑ t, (v t + (V t - v t)/k)) = mass v + (mass V - mass v)/k

theorem lifted_variance : lifted_variance_stmt := by
  intro T V v k
  rw [Finset.sum_add_distrib, ← sum_quotient, Finset.sum_sub_distrib]
  rfl

def tensor_cost_stmt : Prop :=
  ∀ {k R V v A : ℝ}, 0 < k →
    R ≤ A/(1/2) + (1/2)*(corr (1/2)*(v+(V-v)/k)) →
    R ≤ 2*A + (v + (V-v)/k)/2

theorem tensor_cost : tensor_cost_stmt := by
  intro k R V v A _ h
  have hc : corr (1/2) = 1 := by norm_num [corr]
  rw [hc] at h
  linarith

def interpolate_at_stmt : Prop :=
  ∀ {k R V v A θ : ℝ}, 0 < k → 0 ≤ v → v ≤ V → 1 ≤ k*θ →
    R ≤ 2*A + (v + (V-v)/k)/2 → R - penalty θ V v ≤ 2*A

theorem interpolate_at : interpolate_at_stmt := by
  intro k R V v A θ hk hv hs ht h
  have h1 : (V-v)/k ≤ θ*(V-v) := by
    rw [div_le_iff₀ hk]
    linarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hs)]
  have h2 := div_nonneg (sub_nonneg.mpr hs) hk.le
  unfold penalty
  linarith

def interpolate_before_stmt : Prop :=
  ∀ {k R V v A θ T M : ℝ}, 0 < k → 0 ≤ v → v ≤ V → V ≤ T → T ≤ k*M → 0 ≤ θ →
    R ≤ 2*A + (v + (V-v)/k)/2 → R - penalty θ V v ≤ 2*A + M/2

theorem interpolate_before : interpolate_before_stmt := by
  intro k R V v A θ T M hk hv hV ht hm hθ h
  have hc : (V-v)/k ≤ M := by rw [div_le_iff₀ hk]; linarith
  unfold penalty
  linarith [mul_nonneg hθ (sub_nonneg.mpr hV)]

def small_entropy_stmt : Prop :=
  ∀ {θ V v R : ℝ}, 0 < θ → θ ≤ 1 → 0 ≤ v → v ≤ V →
    R ≤ 1/(θ/2) + corr (θ/2) * (θ/2) * V → R - penalty θ V v ≤ 2/θ

theorem small_entropy : small_entropy_stmt := by
  intro θ V v R hθ hu hv hV h
  have hc := (correction_bounds (b := θ/2) (by linarith) (by linarith)).2
  have hf : 1/(θ/2) = 2/θ := by ring
  rw [hf] at h
  have ha := mul_le_mul_of_nonneg_right hc (mul_nonneg hθ.le (hv.trans hV))
  unfold penalty
  linarith [mul_nonneg hθ.le (hv.trans hV), mul_nonneg (sub_nonneg.mpr hu) hv]

/- From the two-outcome experiment to a penalty for learning the signs. -/

def reverse_log_stmt : Prop :=
  ∀ {x : ℝ}, -1 < x → x ≤ 1 → Real.log (1+x) ≤ x-x^2/4

theorem reverse_log : reverse_log_stmt := by
  intro x h0 h1
  have hp : 0 < 1+x := by linarith
  have hq : 0 < 1 + -(x/2) := by linarith
  have h := Real.log_le_sub_one_of_pos (mul_pos hp hq)
  rw [Real.log_mul hp.ne' hq.ne'] at h
  have hl := scalar_log (x := -(x/2)) (b := 1/2) (by norm_num) le_rfl (by linarith)
  have hc : corr (1/2) = 1 := by norm_num [corr]
  rw [hc] at hl
  linarith

def coin (s y : ℝ) := (1+s*y)/2

def price (s y e : ℝ) := 1/2 - s*e/(4*(1+s*y))

def edge (s y a : ℝ) := price s y y - price s y a

def bounded_product_stmt : Prop :=
  ∀ {x y c : ℝ}, |x| ≤ c → |y| ≤ 1 → -c ≤ x*y ∧ x*y ≤ c

theorem bounded_product : bounded_product_stmt := by
  intro x y c hx hy
  apply abs_le.mp
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx

def fair_coin_stmt : Prop :=
  ∀ {s y : ℝ}, |s| ≤ 1/8 → |y| ≤ 1 →
    coin s y + coin (-s) y = 1 ∧ 7/16 ≤ coin s y ∧ coin s y ≤ 9/16

theorem fair_coin : fair_coin_stmt := by
  intro s y hs hy
  obtain ⟨h1, h2⟩ := bounded_product hs hy
  unfold coin
  exact ⟨by ring, by linarith, by linarith⟩

def price_range_stmt : Prop :=
  ∀ {s y e : ℝ}, |s| ≤ 1/8 → |y| ≤ 1 → |e| ≤ 1 →
    0 ≤ price s y e ∧ price s y e ≤ 1

theorem price_range : price_range_stmt := by
  intro s y e hs hy he
  have hp : 0 < 4*(1+s*y) := by linarith [(bounded_product hs hy).1]
  obtain ⟨hl, hu⟩ := bounded_product hs he
  unfold price
  constructor
  · rw [sub_nonneg, div_le_iff₀ hp]
    linarith [(bounded_product hs hy).1]
  · rw [sub_le_comm, le_div_iff₀ hp]
    linarith [(bounded_product hs hy).1]

def odds_identity_stmt : Prop :=
  ∀ {s y : ℝ} (a : ℝ), |s| ≤ 1/8 → |y| ≤ 1 →
    coin s a / coin s y = 1 + 4 * edge s y a

theorem odds_identity : odds_identity_stmt := by
  intro s y a hs hy
  have hp : 0 < 1+s*y := by linarith [(bounded_product hs hy).1]
  unfold coin edge price
  field_simp
  ring

def sign_score_stmt : Prop :=
  ∀ {s y a : ℝ}, |s| ≤ 1/8 → |y| ≤ 1 → |a| ≤ 1 →
    Real.log (coin s a / coin s y) ≤ 4 * (edge s y a - edge s y a ^ 2)

theorem sign_score : sign_score_stmt := by
  intro s y a hs hy ha
  obtain ⟨_, hl, hu⟩ := fair_coin hs hy
  obtain ⟨_, hl', hu'⟩ := fair_coin hs ha
  have hp : 0 < coin s y := by linarith
  have h1 := div_pos (show 0 < coin s a by linarith) hp
  have h2 : coin s a / coin s y ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  rw [odds_identity a hs hy] at h1 h2 ⊢
  have h := reverse_log (x := 4*edge s y a) (by linarith) (by linarith)
  linarith

def sign_sequence_stmt : Prop :=
  ∀ {T : ℕ} {s y a : Vec T} {θ V : ℝ}, 0 ≤ θ → V ≤ (T : ℝ) →
    (∀ t, |s t| ≤ 1/8) → (∀ t, |y t| ≤ 1) → (∀ t, |a t| ≤ 1) →
    let r := fun t => edge (s t) (y t) (a t)
    mass r - penalty θ V (∑ t, r t ^ 2) ≥
      (∑ t, Real.log (coin (s t) (a t) / coin (s t) (y t))) / 4 - θ * (T : ℝ)

theorem sign_sequence : sign_sequence_stmt := by
  intro T s y a θ V hθ hv hs hy ha r
  have h : (∑ t, Real.log (coin (s t) (a t) / coin (s t) (y t))) ≤
      ∑ t, 4 * (r t - r t ^ 2) :=
    Finset.sum_le_sum fun t _ => sign_score (hs t) (hy t) (ha t)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at h
  have h0 : 0 ≤ ∑ t, r t ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold mass penalty
  linarith [mul_nonneg hθ h0, mul_le_mul_of_nonneg_left hv hθ]

/- Finite reductions for logarithmic loss. An outcome law is a row of P.
The prior-weighted average is a law even if individual rows have zeros. -/

def relative {d : ℕ} (p z : Vec d) := negH p - mean p (fun j => Real.log (z j))

def law_kl_stmt : Prop :=
  ∀ {d : ℕ} {p q : Vec d}, Prob p → Prob q → (∀ i, 0 < q i) → 0 ≤ relative p q

theorem law_kl : law_kl_stmt := by
  intro d p q hp hq hu
  have h : (∑ j, p j * (Real.log (q j) - Real.log (p j))) ≤ ∑ j, (q j - p j) :=
    Finset.sum_le_sum fun j _ => scalar_gibbs (hp.nn j) (hu j)
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  have h1 : ∑ j, q j = 1 := hq.unit
  have h2 : ∑ j, p j = 1 := hp.unit
  rw [h1, h2] at h
  unfold relative negH mean
  linarith

def information {k d : ℕ} (p : Vec k) (P : Table k d) :=
  mean p (fun i => relative (P i) (mix p P))

def average_log_loss_stmt : Prop :=
  ∀ {d k : ℕ} (p : Vec k) (P : Table k d) (q : Vec d),
    mean p (fun i => relative (P i) q) =
    mean p (fun i => negH (P i)) - mean (mix p P) (fun j => Real.log (q j))

theorem average_log_loss : average_log_loss_stmt := by
  intro d k p P q
  rw [mix_pair]
  simp only [relative, mean, mul_sub, Finset.sum_sub_distrib]

def information_identity_stmt : Prop :=
  ∀ {d k : ℕ} (p : Vec k) (P : Table k d) (q : Vec d),
    mean p (fun i => relative (P i) q) = information p P + relative (mix p P) q

theorem information_identity : information_identity_stmt := by
  intro d k p P q
  unfold information
  rw [average_log_loss, average_log_loss]
  unfold relative negH
  ring

def information_floor_stmt : Prop :=
  ∀ {d k : ℕ} {p : Vec k} {P : Table k d} {q : Vec d},
    Prob p → (∀ i, Prob (P i)) → Prob q → (∀ j, 0 < q j) →
    information p P ≤ mean p (fun i => relative (P i) q)

theorem information_floor : information_floor_stmt := by
  intro d k p P q hp hP hq hu
  have hm : Prob (mix p P) := ⟨mix_nn hp.nn hP, (mix_mass hP).trans hp.unit⟩
  rw [information_identity]
  exact le_add_of_nonneg_right (law_kl hm hq hu)

def tiltLaw {d : ℕ} (p f : Vec d) : Vec d := fun i => p i * f i / mean p f

def tilt_valid_stmt : Prop :=
  ∀ {d : ℕ} {p f : Vec d}, (∀ i, 0 < p i) → (∀ i, 0 < f i) → 0 < mean p f →
    Prob (tiltLaw p f) ∧ ∀ i, 0 < tiltLaw p f i

theorem tilt_valid : tilt_valid_stmt := by
  intro d p f hp hf hm
  have ht : ∀ i, 0 < tiltLaw p f i := fun i => div_pos (mul_pos (hp i) (hf i)) hm
  refine ⟨⟨fun i => (ht i).le, ?_⟩, ht⟩
  unfold mass tiltLaw
  rw [← sum_quotient]
  exact div_self hm.ne'

def finite_change_stmt : Prop :=
  ∀ {d : ℕ} {p q f : Vec d}, Prob q → (∀ i, 0 < p i) → (∀ i, 0 < f i) →
    0 < mean p f →
    mean q (fun i => Real.log (f i)) ≤ relative q p + Real.log (mean p f)

theorem finite_change : finite_change_stmt := by
  intro d p q f hq hp hf hm
  have ht := tilt_valid hp hf hm
  have h := law_kl hq ht.1 ht.2
  have heq (i) : Real.log (tiltLaw p f i) =
      Real.log (p i) + Real.log (f i) - Real.log (mean p f) := by
    unfold tiltLaw
    rw [Real.log_div (mul_pos (hp i) (hf i)).ne' hm.ne', Real.log_mul (hp i).ne' (hf i).ne']
  have h1 : ∑ i, q i = 1 := hq.unit
  unfold relative mean at h ⊢
  simp only [heq, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
  rw [← Finset.sum_mul, h1, one_mul] at h
  unfold mean at h
  linarith

def multiplier_stmt : Prop :=
  ∀ {d : ℕ} {p f : Vec d}, 0 < mean p f →
    mean p (fun i => f i / mean p f) = 1

theorem multiplier : multiplier_stmt := by
  intro d p f hp
  change (∑ i, p i * (f i / mean p f)) = _
  have hdiv : ∀ (v : Vec d) (b : ℝ), (∑ i, v i) / b = ∑ i, v i / b := fun v b => sum_quotient v b
  simp only [← mul_div_assoc, ← hdiv]
  exact div_self hp.ne'

def multiplier_cost_stmt : Prop :=
  ∀ {k d : ℕ} {q : Vec k} {p : Vec d} {F : Table k d},
    Prob q → Prob p → (∀ i, 0 < mean p (F i)) →
    mean q (fun i => Real.log (mean p (F i))) ≤ mean p (mix q F) - 1

theorem multiplier_cost : multiplier_cost_stmt := by
  intro k d q p F hq _ hm
  have h : mean q (fun i => Real.log (mean p (F i))) ≤
      ∑ i, q i * (mean p (F i)-1) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hm i)) (hq.nn i)
  apply h.trans
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [show ∑ i, q i = 1 from hq.unit]
  have he : mean p (mix q F) = mean q (fun i => mean p (F i)) := by
    simp only [mean, mix, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  exact le_of_eq (congrArg (· - 1) he.symm)

/- Uniform scalar bounds for the long game. The shift and fourth
moment permit a coefficient one on the target logarithm. -/

def raised (v y : ℝ) := y + 200*v

def floorPay (v M u : ℝ) := max v (M+u)

def tangent_log_stmt : Prop :=
  ∀ {x y : ℝ}, 0 < x → 0 < y → Real.log x - Real.log y ≤ (x-y)/y

theorem tangent_log : tangent_log_stmt := by
  intro x y hx hy
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  rw [sub_div, div_self hy.ne']
  exact h

def log_mixture_stmt : Prop :=
  ∀ {h x : ℝ}, 0 ≤ h → h ≤ 1 → 0 < x →
    (1-h)*Real.log x ≤ Real.log (h+(1-h)*x)

theorem log_mixture : log_mixture_stmt := by
  intro h x hh hu hx
  let y := h+(1-h)*x
  have he := sub_nonneg.mpr hu
  have hy : 0 < y := by
    rcases hh.eq_or_lt with rfl | hp
    · simpa [y] using hx
    · exact add_pos_of_pos_of_nonneg hp (mul_nonneg he hx.le)
  have h1 := tangent_log (x := 1) zero_lt_one hy
  rw [Real.log_one] at h1
  have ha := mul_le_mul_of_nonneg_left h1 hh
  have hb := mul_le_mul_of_nonneg_left (tangent_log hx hy) he
  have hc : h*((1-y)/y)+(1-h)*((x-y)/y) = 0 := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    have hn : h*(1-y)+(1-h)*(x-y) = 0 := by unfold y; ring
    rw [hn, zero_div]
  change _ ≤ Real.log y
  linarith

def floor_upper_stmt : Prop :=
  ∀ {v M : ℝ} (u : ℝ), v < M →
    floorPay v M u ≤ M + u + u^2/(4*(M-v))

theorem floor_upper : floor_upper_stmt := by
  intro v M u hv
  have hp : 0 < 4*(M-v) := by linarith
  refine max_le ?_ (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hp.le))
  rw [← sub_le_iff_le_add', le_div_iff₀ hp]
  linarith [sq_nonneg (u+2*(M-v))]

def log_relative_stmt : Prop :=
  ∀ {M u : ℝ}, 0 < M → -M/2 ≤ u →
    Real.log M + u/M - (u/M)^2 ≤ Real.log (M+u)

theorem log_relative : log_relative_stmt := by
  intro M u hm hu
  have hq : -(1/2) ≤ u/M := (le_div_iff₀ hm).mpr (by linarith)
  have h := scalar_log (by norm_num) le_rfl hq
  have hv : corr (1/2) = 1 := by norm_num [corr]
  have hp : 0 < 1 + u/M := by linarith
  have he : M+u = M*(1+u/M) := by rw [mul_add, mul_one, mul_div_cancel₀ _ hm.ne']
  rw [hv] at h
  rw [he, Real.log_mul hm.ne' hp.ne']
  linarith

def far_fourth_stmt : Prop :=
  ∀ {M u : ℝ}, 0 < M → u < -M/2 → M^4 ≤ 16*u^4

theorem far_fourth : far_fourth_stmt := by
  intro M u hm hu
  have h := pow_le_pow_left₀ hm.le (show M ≤ -2*u by linarith) 4
  linarith

def floor_lower_stmt : Prop :=
  ∀ {v M : ℝ} (u : ℝ), 0 < v → 0 < M →
    Real.log M + u/M - u^2/M^2 - 16*u^4/(v*M^3) ≤ Real.log (floorPay v M u)

theorem floor_lower : floor_lower_stmt := by
  intro v M u hv hm
  rcases le_or_gt (-M/2) u with h | h
  · have hp : 0 < M+u := by linarith
    have h1 := (log_relative hm h).trans (Real.log_le_log hp (le_max_right v (M+u)))
    rw [div_pow] at h1
    exact (sub_le_self _ (by positivity)).trans h1
  · have he : M/v ≤ 16*u^4/(v*M^3) := by
      rw [div_le_div_iff₀ hv (by positivity)]
      linarith [mul_le_mul_of_nonneg_right (far_fourth hm h) hv.le]
    have h1 := tangent_log hm hv
    rw [sub_div, div_self hv.ne'] at h1
    have h2 : u/M ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le
    have h3 : 0 ≤ u^2/M^2 := by positivity
    have h4 : Real.log v ≤ Real.log (floorPay v M u) :=
      Real.log_le_log hv (le_max_left _ _)
    linarith

def floor_compensation_stmt : Prop :=
  ∀ {v y M W K : ℝ}, 0 < v → 0 < y → M = raised v y →
    W ≤ 2*v*y → K ≤ 12*v^2*y^2 →
    Real.log y ≤ Real.log M - W/M^2 - 16*K/(v*M^3)

theorem floor_compensation : floor_compensation_stmt := by
  intro v y M W K hv hy he hw hk
  unfold raised at he
  have hm : 0 < M := by linarith
  have h : y ≤ M := by linarith
  have h1 : W/M^2 ≤ 2*v/M := by
    rw [div_le_div_iff₀ (by positivity) hm]
    have hb : W ≤ 2*v*M := hw.trans (mul_le_mul_of_nonneg_left h (by positivity))
    linarith [mul_le_mul_of_nonneg_right hb hm.le]
  have h2 : 16*K/(v*M^3) ≤ 192*v/M := by
    rw [div_le_div_iff₀ (by positivity) hm]
    have hb : K ≤ 12*v^2*M^2 :=
      hk.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le h 2) (by positivity))
    linarith [mul_le_mul_of_nonneg_right hb hm.le]
  have hp := tangent_log hy hm
  rw [show y-M = -(200*v) by linarith, neg_div, mul_div_assoc] at hp
  rw [mul_div_assoc] at h1
  rw [mul_div_assoc 192 v M] at h2
  linarith [div_pos hv hm]

def fourth {d : ℕ} (p u : Vec d) := ∑ i, p i * (u i)^4

def sum_floor_cost_stmt : Prop :=
  ∀ {d : ℕ} {p u : Vec d} {v M : ℝ}, Prob p → v < M → mean p u = 0 →
    mean p (fun i => floorPay v M (u i)) ≤ M + second p u/(4*(M-v))

theorem sum_floor_cost : sum_floor_cost_stmt := by
  intro d p u v M hp hv hu
  calc
    _ ≤ ∑ i, p i * (M + u i + u i^2/(4*(M-v))) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (floor_upper _ hv) (hp.nn i)
    _ = _ := by
      have hm : ∑ i, p i = 1 := hp.unit
      have h : ∑ i, p i * u i = 0 := hu
      have hdiv : ∀ (v : Vec d) (b : ℝ), (∑ i, v i) / b = ∑ i, v i / b := fun v b => sum_quotient v b
      simp only [mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← hdiv,
        ← Finset.sum_mul, hm, h, one_mul, add_zero, second]

def sum_floor_log_stmt : Prop :=
  ∀ {d : ℕ} {p u : Vec d} {v M : ℝ}, Prob p → 0 < v → 0 < M → mean p u = 0 →
    Real.log M - second p u/M^2 - 16*fourth p u/(v*M^3) ≤
      mean p (fun i => Real.log (floorPay v M (u i)))

theorem sum_floor_log : sum_floor_log_stmt := by
  intro d p u v M hp hv hm hu
  calc
    _ = ∑ i, p i * (Real.log M + u i/M - u i^2/M^2 - 16*u i^4/(v*M^3)) := by
      have he : ∑ i, p i = 1 := hp.unit
      have h : ∑ i, p i * u i = 0 := hu
      have h4 : ∑ i, p i * (16*u i^4) = 16*fourth p u := by
        rw [fourth, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hdiv : ∀ (v : Vec d) (b : ℝ), (∑ i, v i) / b = ∑ i, v i / b := fun v b => sum_quotient v b
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← mul_div_assoc, ← hdiv, ← Finset.sum_mul, he, h4, h, zero_div,
        one_mul, add_zero, second]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (floor_lower _ hv hm) (hp.nn i)

def two_moment_test_stmt : Prop :=
  ∀ {d : ℕ} {p u : Vec d} {v y : ℝ}, Prob p → 0 < v → 0 < y → mean p u = 0 →
    second p u ≤ 2*v*y → fourth p u ≤ 12*v^2*y^2 →
    let f := fun i => floorPay v (raised v y) (u i)
    mean p f ≤ y + 201*v ∧ Real.log y ≤ mean p (fun i => Real.log (f i))

theorem two_moment_test : two_moment_test_stmt := by
  intro d p u v y hp hv hy hu hw hk f
  have hm : v < raised v y := by unfold raised; linarith
  constructor
  · apply (sum_floor_cost hp hm hu).trans
    have hc : second p u/(4*(raised v y-v)) ≤ v := by
      rw [div_le_iff₀ (by linarith)]
      unfold raised
      linarith [sq_nonneg v, mul_pos hv hy]
    unfold raised at hc ⊢
    linarith
  · exact (floor_compensation hv hy rfl hw hk).trans
      (sum_floor_log hp hv (hv.trans hm) hu)

def moderate_trace_stmt : Prop :=
  ∀ {x s h v W : ℝ}, 0 ≤ x → 0 ≤ v → 0 ≤ h → h ≤ 1/2 → s ≤ 2*h →
    W ≤ v*(x+s) → W ≤ 2*v*(h+(1-h)*x)

theorem moderate_trace : moderate_trace_stmt := by
  intro x s h v W hx hv _ hh hs hw
  have he : x+s ≤ 2*(h+(1-h)*x) := by linarith [mul_le_mul_of_nonneg_right hh hx]
  linarith [mul_le_mul_of_nonneg_left he hv]

def spectral_quadratic_stmt : Prop :=
  ∀ {d : ℕ} {p x : Vec d} {b : ℝ}, (∀ j, 0 ≤ p j) →
    (∀ j, 0 ≤ x j) → (∀ j, x j ≤ b) → second p x ≤ b * mean p x

theorem spectral_quadratic : spectral_quadratic_stmt := by
  intro d p x b hp hx hu
  unfold second mean
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hu j) (hx j)) (hp j)]

def trace_reduction_stmt : Prop :=
  ∀ {d r b x s V C W : ℝ}, 0 < d → 0 < r → C ≤ d*b*(d*x+d*b*s) →
    V ≤ C/(d^3*r) → W ≤ V → W ≤ (b/(d*r))*(x+b*s)

theorem trace_reduction : trace_reduction_stmt := by
  intro d r b x s V C W hd hr h hv hw
  apply (hw.trans hv).trans
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ d^3*r)).trans
  apply le_of_eq
  field_simp

def fourth_from_variance_stmt : Prop :=
  ∀ {V K v y : ℝ}, 0 ≤ V → V ≤ 2*v*y → K ≤ 3*V^2 → K ≤ 12*v^2*y^2

theorem fourth_from_variance : fourth_from_variance_stmt := by
  intro V K v y h0 hv hk
  linarith [pow_le_pow_left₀ h0 hv 2]

def determinant_price_stmt : Prop :=
  ∀ {a b c : ℝ}, 0 < a → 0 < b → 0 < c → a^3 ≤ c*b^2 →
    3/4*Real.log a ≤ 1/2*Real.log b + Real.log c/4

theorem determinant_price : determinant_price_stmt := by
  intro a b c ha hb hc h
  have ht := Real.log_le_log (pow_pos ha 3) h
  rw [Real.log_pow, Real.log_mul hc.ne' (pow_pos hb 2).ne', Real.log_pow] at ht
  push_cast at ht
  linarith

def uniform_error_stmt : Prop :=
  ∀ {m L h A B R : ℝ}, 0 ≤ m → 0 ≤ A → 0 ≤ B → 0 ≤ h → h ≤ 1/2 →
    h * L ≤ B → (1-h)*R ≤ (m/2)*L + A*m →
    R ≤ (m/2)*L + (2*A+B)*m

theorem uniform_error : uniform_error_stmt := by
  intro m L h A B R hm ha hb _ hh hl he
  apply le_of_mul_le_mul_left _ (show 0 < 1-h by linarith)
  have h1 := mul_le_mul_of_nonneg_right hl hm
  have h2 := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ (2*A+B)*m by positivity)
  linarith

/- The supporting operator in §15 is supplied geometrically. Here its
scores on an arbitrary list of effects are the entries of h. -/

def nodePrice {k : ℕ} (C : ℝ) (h : Vec k) : Vec k := fun i => h i / C

def node_law_stmt : Prop :=
  ∀ {k : ℕ} {C : ℝ} {h : Vec k}, 0 < C → (∀ i, 0 ≤ h i) →
    mass h = C → Prob (nodePrice C h)

theorem node_law : node_law_stmt := by
  intro k C h hc hn he
  refine ⟨fun i => div_nonneg (hn i) hc.le, ?_⟩
  change (∑ i, h i / C) = 1
  rw [← sum_quotient, show ∑ i, h i = C from he, div_self hc.ne']

def child_majorant_stmt : Prop :=
  ∀ {k : ℕ} {C : ℝ} {f h : Vec k}, 0 < C → (∀ i, f i ≤ h i) →
    ∀ i, f i ≤ C * nodePrice C h i

theorem child_majorant : child_majorant_stmt := by
  intro k C f h hc he i
  unfold nodePrice
  rw [mul_div_cancel₀ _ hc.ne']
  exact he i

def contact_stmt : Prop :=
  ∀ {k : ℕ} {f h : Vec k}, (∀ i, f i ≤ h i) → mass f = mass h →
    ∀ i, f i = h i

theorem contact : contact_stmt := by
  intro k f h he hm i
  by_contra hne
  have lt := Finset.sum_lt_sum (s := univ) (f := f) (g := h)
    (fun j _ => he j) ⟨i, mem_univ _, lt_of_le_of_ne (he i) hne⟩
  exact (ne_of_lt lt) hm

def leaf_lower_stmt : Prop :=
  ∀ {k : ℕ} {p f : Vec k} {C : ℝ}, Prob p →
    (∀ i, f i ≤ C * p i) → mass f ≤ C

theorem leaf_lower : leaf_lower_stmt := by
  intro k p f C hp he
  calc
    _ ≤ ∑ i, C * p i := Finset.sum_le_sum fun i _ => he i
    _ = C := by rw [← Finset.mul_sum, show ∑ i, p i = 1 from hp.unit, mul_one]

def path_budget_stmt : Prop :=
  ∀ {T : ℕ} (C : Vec (T+1)) (p : Vec T), (∀ t, 0 < C t) →
    (∀ i, 0 < p i) → (∀ i, C i.succ ≤ C i.castSucc * p i) →
    Real.log (C (Fin.last T)) ≤ Real.log (C 0) + ∑ i, Real.log (p i)

theorem path_budget : path_budget_stmt := by
  intro T C p hc hp he
  refine mass_from_increments (fun t => Real.log (C t)) (fun i => Real.log (p i)) ?_
  intro i
  have hs := Real.log_le_log (hc _) (he i)
  rw [Real.log_mul (hc _).ne' (hp i).ne'] at hs
  exact hs

def leaf_change_stmt : Prop :=
  ∀ {d k : ℕ} (q : Vec d) (L : Table d k) (f : Vec k),
    (∀ i, 0 < mix q L i) →
    mean q (fun u => mean (L u) (fun i => f i / mix q L i)) = mass f

theorem leaf_change : leaf_change_stmt := by
  intro d k q L f he
  rw [← mix_pair]
  exact Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ (he i).ne'

/- The likelihood of a nearby square in the spherical chart, including
at a singular maximum. Here s is the squared tangent norm. -/

def near_kkt_stmt : Prop :=
  ∀ {T : ℕ} (u : Vec T) {s : ℝ},
    (∑ i, u i ^ 2) ≤ T*s → (T : ℝ)*s ≤ 1/16 → ∀ i, |u i| ≤ 1/4

theorem near_kkt : near_kkt_stmt := by
  intro T u s he ht i
  have h : u i ^ 2 ≤ ∑ j, u j ^ 2 :=
    Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  have l : u i ^ 2 ≤ (1/4 : ℝ) ^ 2 := by linarith
  exact (sq_le_sq.mp l).trans_eq (abs_of_nonneg (by norm_num))

def chart_ratio_stmt : Prop :=
  ∀ {u s a : ℝ}, |u| ≤ 1/4 → 0 ≤ s → (1+u)^2/(1+s) ≤ a →
    0 < a ∧ 2*u - 2*u^2 - s ≤ Real.log a

theorem chart_ratio : chart_ratio_stmt := by
  intro u s a hu hs ha
  have hl := (abs_le.mp hu).1
  have hp : 0 < 1+u := by linarith
  have hq : 0 < 1+s := by linarith
  have hb := div_pos (pow_pos hp 2) hq
  refine ⟨hb.trans_le ha, ?_⟩
  have he := scalar_log (b := 1/2) (x := u) (by norm_num) le_rfl (by linarith)
  norm_num [corr] at he
  have ht := Real.log_le_log hb ha
  rw [Real.log_div (pow_pos hp 2).ne' hq.ne', Real.log_pow] at ht
  push_cast at ht
  linarith [Real.log_le_sub_one_of_pos hq]

def chart_log_stmt : Prop :=
  ∀ {T : ℕ} (u a : Vec T) {s : ℝ},
    0 ≤ s → (∑ i, u i) = 0 → (∑ i, u i ^ 2) ≤ T*s → (T : ℝ)*s ≤ 1/16 →
    (∀ i, (1+u i)^2/(1+s) ≤ a i) →
    -3*T*s ≤ ∑ i, Real.log (a i)

theorem chart_log : chart_log_stmt := by
  intro T u a s hs hm he ht ha
  calc
    _ ≤ ∑ i, (2*u i - 2*u i^2 - s) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      (chart_ratio (near_kkt u he ht i) hs (ha i)).2

def scalar_trace_kkt_stmt : Prop :=
  ∀ {k T : ℕ} (p : Vec k) (A : Table T k) (f : Vec T),
    (∀ t, 0 < f t) → (∀ t, mean p (A t) = f t) →
    mean p (fun j => ∑ t, A t j / f t) = T

theorem scalar_trace_kkt : scalar_trace_kkt_stmt := by
  intro k T p A f hf he
  unfold mean
  simp only [Finset.mul_sum, ← mul_div_assoc]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _ : Fin T, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← sum_quotient]
      exact (congrArg (· / f t) (he t)).trans (div_self (hf t).ne')
    _ = T := by simp

def contact_on_support_stmt : Prop :=
  ∀ {k : ℕ} {p g : Vec k} {B : ℝ}, Prob p → (∀ i, g i ≤ B) →
    mean p g = B → ∀ i, 0 < p i → g i = B

theorem contact_on_support : contact_on_support_stmt := by
  intro k p g B hp hg hm i hi
  have he : mass (fun j => p j * g j) = mass (fun j => p j * B) := by
    change mean p g = ∑ j, p j * B
    rw [hm, ← Finset.sum_mul, show ∑ j, p j = 1 from hp.unit, one_mul]
  exact mul_left_cancel₀ hi.ne' (contact (fun j => mul_le_mul_of_nonneg_left (hg j)
    (hp.nn j)) he i)

/- The finite extremum over second measurements from (40).
The overlap magnitudes z satisfy ∑ pᵢ zᵢ² = 1 in trace weights.
Here a is the inverse square root of the dimension. -/

def pairScore (x : ℝ) := (1+x)^2/4

def bisector_inequality_stmt : Prop :=
  ∀ {x y z : ℝ}, 0 ≤ x → 0 ≤ y → x+y ≤ 1+z → x*y ≤ pairScore z

theorem bisector_inequality : bisector_inequality_stmt := by
  intro x y z hx hy he
  unfold pairScore
  nlinarith [sq_nonneg (x-y), pow_le_pow_left₀ (add_nonneg hx hy) he 2]

def flat_cost_stmt : Prop :=
  ∀ {k : ℕ} {p z : Vec k} {d a : ℝ}, mass p = d → second p z = 1 → d*a^2 = 1 →
    (∑ i, p i * (z i - a)^2) = 2*a*(d*a - mean p z)

theorem flat_cost : flat_cost_stmt := by
  intro k p z d a hm hs ha
  calc
    _ = ∑ i, (p i * z i^2 - 2*a*(p i * z i) + p i * a^2) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, show ∑ i, p i = d from hm,
        show ∑ i, p i * z i^2 = 1 from hs]
      unfold mean
      linarith

def second_design_stmt : Prop :=
  ∀ {k : ℕ} {p z : Vec k} {d a : ℝ}, mass p = d → (∀ i, 0 ≤ p i) →
    second p z = 1 → d*a^2 = 1 → 0 < a →
    mean p (fun i => pairScore (z i)) ≤ d * pairScore a

theorem second_design : second_design_stmt := by
  intro k p z d a hm hp hs he ha
  have hn : 0 ≤ ∑ i, p i * (z i - a)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  rw [flat_cost hm hs he] at hn
  have hb : mean p z ≤ d*a :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (by positivity : 0 < 2*a))
  calc
    _ = ∑ i, (p i + 2*(p i * z i) + p i * z i^2)/4 :=
      Finset.sum_congr rfl fun _ _ => by unfold pairScore; ring
    _ ≤ _ := by
      rw [← sum_quotient, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, show ∑ i, p i = d from hm,
        show ∑ i, p i * z i^2 = 1 from hs]
      unfold mean at hb
      unfold pairScore
      linarith

def constant_design_stmt : Prop :=
  ∀ {k : ℕ} (p : Vec k) {d a : ℝ}, mass p = d → d*a^2 = 1 →
    second p (fun _ => a) = 1 ∧ mean p (fun _ => pairScore a) = d * pairScore a

theorem constant_design : constant_design_stmt := by
  intro k p d a hm he
  unfold mean second
  rw [← Finset.sum_mul, ← Finset.sum_mul, show ∑ i, p i = d from hm]
  exact ⟨he, rfl⟩

def two_measurements_stmt : Prop :=
  ∀ {k n : ℕ} (w : Vec n) (p z : Table n k) {d a : ℝ},
    mass w = d → (∀ i, 0 ≤ w i) → (∀ i, mass (p i) = d) →
    (∀ i j, 0 ≤ p i j) → (∀ i, second (p i) (z i) = 1) → d*a^2 = 1 → 0 < a →
    mean w (fun i => mean (p i) (fun j => pairScore (z i j))) ≤ d^2 * pairScore a

theorem two_measurements : two_measurements_stmt := by
  intro k n w p z d a hw hn hm hp hs he ha
  calc
    _ ≤ ∑ i, w i * (d * pairScore a) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (second_design (hm i) (hp i) (hs i) he ha) (hn i)
    _ = _ := by rw [← Finset.sum_mul, show ∑ i, w i = d from hw]; ring

/- Coordinate formulas for the empirical measurement and the limiting
comparison of fixed and adaptive designs. -/

def empirical_unity_stmt : Prop :=
  ∀ {T : ℕ} (x f : Vec T) {e : ℝ}, 0 < (T : ℝ) →
    (∑ i, x i / f i) = T*e → (∑ i, x i / (T*f i)) = e

theorem empirical_unity : empirical_unity_stmt := by
  intro T x f e ht he
  calc
    _ = ∑ i, x i / f i / T := Finset.sum_congr rfl fun i _ => by
      rw [div_mul_eq_div_div_swap]
    _ = e := by rw [← sum_quotient, he, mul_div_cancel_left₀ _ ht.ne']

def empirical_curvature_stmt : Prop :=
  ∀ {T : ℕ} (x y f : Vec T), 0 < (T : ℝ) → (∀ i, 0 < f i) →
    (∑ i, (x i/(T*f i)) * (y i/(T*f i)) / (f i/(T*f i))) =
      (∑ i, x i*y i / (f i)^2) / T

theorem empirical_curvature : empirical_curvature_stmt := by
  intro T x y f ht hf
  rw [sum_quotient]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := hf i
  field_simp

def transverse_information_stmt : Prop :=
  ∀ {a x y z c : ℝ}, 0 < c → 0 < z → 0 ≤ a →
    x^2 ≤ a*(1-y) → 1-y ≤ c*z → x^2/z ≤ a*c

theorem transverse_information : transverse_information_stmt := by
  intro a x y z c _ hz ha hx hy
  exact (div_le_iff₀ hz).mpr (hx.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hy ha))

def missing_atom_stmt : Prop :=
  ∀ {r t y z : ℝ}, 0 < r → 0 ≤ t → 0 < z → y < 1 →
    1-y ≤ r*z → t/z ≤ t*r/(1-y)

theorem missing_atom : missing_atom_stmt := by
  intro r t y z _ ht hz hy he
  apply (div_le_div_iff₀ hz (sub_pos.mpr hy)).mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he ht

def fixed_gap_stmt : Prop :=
  ∀ {d k : ℕ} {p h : Vec d} {f : Table k d} (q : Vec k),
    Prob p → (∀ j, 0 < p j) → (∀ i j, f i j ≤ h j) →
    (∀ i, ∃ j, f i j < h j) → Prob q →
    mean q (fun i => mean p (f i)) < mean p h

theorem fixed_gap : fixed_gap_stmt := by
  intro d k p h f q _ hp he ht hq
  have hi : ∀ i, mean p (f i) < mean p h := by
    intro i
    obtain ⟨j,hj⟩ := ht i
    exact Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (he i a) (hp a).le)
      ⟨j, mem_univ _, mul_lt_mul_of_pos_left hj (hp j)⟩
  have hex : ∃ i, 0 < q i := by
    by_contra hn
    have ha : ∀ i, q i ≤ 0 := fun i => le_of_not_gt (fun hi => hn ⟨i, hi⟩)
    have hz := Finset.sum_nonpos (s := univ) (f := q) (fun i _ => ha i)
    exact not_lt_of_ge hz (show 0 < ∑ i, q i by rw [show ∑ i, q i = 1 from hq.unit]; norm_num)
  obtain ⟨j,hj⟩ := hex
  calc
    _ < ∑ i, q i * mean p h :=
      Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hi i).le (hq.nn i))
        ⟨j, mem_univ _, mul_lt_mul_of_pos_left (hi j) hj⟩
    _ = _ := by rw [← Finset.sum_mul, show ∑ i, q i = 1 from hq.unit, one_mul]

end

end DensityGames

-- Public statement comparisons and dependency reports.
example : DensityGames.sum_quotient_stmt := DensityGames.sum_quotient
#print axioms DensityGames.sum_quotient
example : DensityGames.mix_pair_stmt := DensityGames.mix_pair
#print axioms DensityGames.mix_pair
example : DensityGames.mix_mass_stmt := DensityGames.mix_mass
#print axioms DensityGames.mix_mass
example : DensityGames.mix_nn_stmt := DensityGames.mix_nn
#print axioms DensityGames.mix_nn
example : DensityGames.rotate_stmt := DensityGames.rotate
#print axioms DensityGames.rotate
example : DensityGames.centered_loss_stmt := DensityGames.centered_loss
#print axioms DensityGames.centered_loss
example : DensityGames.variance_identity_stmt := DensityGames.variance_identity
#print axioms DensityGames.variance_identity
example : DensityGames.jensen_square_stmt := DensityGames.jensen_square
#print axioms DensityGames.jensen_square
example : DensityGames.bounded_second_stmt := DensityGames.bounded_second
#print axioms DensityGames.bounded_second
example : DensityGames.correction_bounds_stmt := DensityGames.correction_bounds
#print axioms DensityGames.correction_bounds
example : DensityGames.derivative_stmt := DensityGames.derivative
#print axioms DensityGames.derivative
example : DensityGames.negative_half_stmt := DensityGames.negative_half
#print axioms DensityGames.negative_half
example : DensityGames.positive_half_stmt := DensityGames.positive_half
#print axioms DensityGames.positive_half
example : DensityGames.scalar_log_stmt := DensityGames.scalar_log
#print axioms DensityGames.scalar_log
example : DensityGames.gain_sandwich_stmt := DensityGames.gain_sandwich
#print axioms DensityGames.gain_sandwich
example : DensityGames.scalar_gibbs_stmt := DensityGames.scalar_gibbs
#print axioms DensityGames.scalar_gibbs
example : DensityGames.weight_column_stmt := DensityGames.weight_column
#print axioms DensityGames.weight_column
example : DensityGames.weight_row_stmt := DensityGames.weight_row
#print axioms DensityGames.weight_row
example : DensityGames.klein_stmt := DensityGames.klein
#print axioms DensityGames.klein
example : DensityGames.entropy_nn_stmt := DensityGames.entropy_nn
#print axioms DensityGames.entropy_nn
example : DensityGames.log_scale_stmt := DensityGames.log_scale
#print axioms DensityGames.log_scale
example : DensityGames.gibbs_stmt := DensityGames.gibbs
#print axioms DensityGames.gibbs
example : DensityGames.prediction_stmt := DensityGames.prediction
#print axioms DensityGames.prediction
example : DensityGames.merge_mass_stmt := DensityGames.merge_mass
#print axioms DensityGames.merge_mass
example : DensityGames.weighted_prob_stmt := DensityGames.weighted_prob
#print axioms DensityGames.weighted_prob
example : DensityGames.trace_majorant_stmt := DensityGames.trace_majorant
#print axioms DensityGames.trace_majorant
example : DensityGames.account_step_stmt := DensityGames.account_step
#print axioms DensityGames.account_step
example : DensityGames.ledger_sum_stmt := DensityGames.ledger_sum
#print axioms DensityGames.ledger_sum
example : DensityGames.round_mass_stmt := DensityGames.round_mass
#print axioms DensityGames.round_mass
example : DensityGames.gain_floor_stmt := DensityGames.gain_floor
#print axioms DensityGames.gain_floor
example : DensityGames.complete_score_stmt := DensityGames.complete_score
#print axioms DensityGames.complete_score
example : DensityGames.telescope_stmt := DensityGames.telescope
#print axioms DensityGames.telescope
example : DensityGames.mass_from_increments_stmt := DensityGames.mass_from_increments
#print axioms DensityGames.mass_from_increments
example : DensityGames.from_steps_stmt := DensityGames.from_steps
#print axioms DensityGames.from_steps
example : DensityGames.wealth_budget_stmt := DensityGames.wealth_budget
#print axioms DensityGames.wealth_budget
example : DensityGames.partial_weight_stmt := DensityGames.partial_weight
#print axioms DensityGames.partial_weight
example : DensityGames.delayed_price_stmt := DensityGames.delayed_price
#print axioms DensityGames.delayed_price
example : DensityGames.delay_cost_stmt := DensityGames.delay_cost
#print axioms DensityGames.delay_cost
example : DensityGames.mesh_round_stmt := DensityGames.mesh_round
#print axioms DensityGames.mesh_round
example : DensityGames.balanced_price_stmt := DensityGames.balanced_price
#print axioms DensityGames.balanced_price
example : DensityGames.dilute_stmt := DensityGames.dilute
#print axioms DensityGames.dilute
example : DensityGames.dilute_log_stmt := DensityGames.dilute_log
#print axioms DensityGames.dilute_log
example : DensityGames.discount_cost_stmt := DensityGames.discount_cost
#print axioms DensityGames.discount_cost
example : DensityGames.clip_bounds_stmt := DensityGames.clip_bounds
#print axioms DensityGames.clip_bounds
example : DensityGames.clip_loss_stmt := DensityGames.clip_loss
#print axioms DensityGames.clip_loss
example : DensityGames.clip_variance_stmt := DensityGames.clip_variance
#print axioms DensityGames.clip_variance
example : DensityGames.inclined_stmt := DensityGames.inclined
#print axioms DensityGames.inclined
example : DensityGames.strict_variance_stmt := DensityGames.strict_variance
#print axioms DensityGames.strict_variance
example : DensityGames.one_account_stmt := DensityGames.one_account
#print axioms DensityGames.one_account
example : DensityGames.attained_budget_stmt := DensityGames.attained_budget
#print axioms DensityGames.attained_budget
example : DensityGames.average_first_stmt := DensityGames.average_first
#print axioms DensityGames.average_first
example : DensityGames.average_square_sum_stmt := DensityGames.average_square_sum
#print axioms DensityGames.average_square_sum
example : DensityGames.two_moments_stmt := DensityGames.two_moments
#print axioms DensityGames.two_moments
example : DensityGames.lifted_variance_stmt := DensityGames.lifted_variance
#print axioms DensityGames.lifted_variance
example : DensityGames.tensor_cost_stmt := DensityGames.tensor_cost
#print axioms DensityGames.tensor_cost
example : DensityGames.interpolate_at_stmt := DensityGames.interpolate_at
#print axioms DensityGames.interpolate_at
example : DensityGames.interpolate_before_stmt := DensityGames.interpolate_before
#print axioms DensityGames.interpolate_before
example : DensityGames.small_entropy_stmt := DensityGames.small_entropy
#print axioms DensityGames.small_entropy
example : DensityGames.reverse_log_stmt := DensityGames.reverse_log
#print axioms DensityGames.reverse_log
example : DensityGames.bounded_product_stmt := DensityGames.bounded_product
#print axioms DensityGames.bounded_product
example : DensityGames.fair_coin_stmt := DensityGames.fair_coin
#print axioms DensityGames.fair_coin
example : DensityGames.price_range_stmt := DensityGames.price_range
#print axioms DensityGames.price_range
example : DensityGames.odds_identity_stmt := DensityGames.odds_identity
#print axioms DensityGames.odds_identity
example : DensityGames.sign_score_stmt := DensityGames.sign_score
#print axioms DensityGames.sign_score
example : DensityGames.sign_sequence_stmt := DensityGames.sign_sequence
#print axioms DensityGames.sign_sequence
example : DensityGames.law_kl_stmt := DensityGames.law_kl
#print axioms DensityGames.law_kl
example : DensityGames.average_log_loss_stmt := DensityGames.average_log_loss
#print axioms DensityGames.average_log_loss
example : DensityGames.information_identity_stmt := DensityGames.information_identity
#print axioms DensityGames.information_identity
example : DensityGames.information_floor_stmt := DensityGames.information_floor
#print axioms DensityGames.information_floor
example : DensityGames.tilt_valid_stmt := DensityGames.tilt_valid
#print axioms DensityGames.tilt_valid
example : DensityGames.finite_change_stmt := DensityGames.finite_change
#print axioms DensityGames.finite_change
example : DensityGames.multiplier_stmt := DensityGames.multiplier
#print axioms DensityGames.multiplier
example : DensityGames.multiplier_cost_stmt := DensityGames.multiplier_cost
#print axioms DensityGames.multiplier_cost
example : DensityGames.tangent_log_stmt := DensityGames.tangent_log
#print axioms DensityGames.tangent_log
example : DensityGames.log_mixture_stmt := DensityGames.log_mixture
#print axioms DensityGames.log_mixture
example : DensityGames.floor_upper_stmt := DensityGames.floor_upper
#print axioms DensityGames.floor_upper
example : DensityGames.log_relative_stmt := DensityGames.log_relative
#print axioms DensityGames.log_relative
example : DensityGames.far_fourth_stmt := DensityGames.far_fourth
#print axioms DensityGames.far_fourth
example : DensityGames.floor_lower_stmt := DensityGames.floor_lower
#print axioms DensityGames.floor_lower
example : DensityGames.floor_compensation_stmt := DensityGames.floor_compensation
#print axioms DensityGames.floor_compensation
example : DensityGames.sum_floor_cost_stmt := DensityGames.sum_floor_cost
#print axioms DensityGames.sum_floor_cost
example : DensityGames.sum_floor_log_stmt := DensityGames.sum_floor_log
#print axioms DensityGames.sum_floor_log
example : DensityGames.two_moment_test_stmt := DensityGames.two_moment_test
#print axioms DensityGames.two_moment_test
example : DensityGames.moderate_trace_stmt := DensityGames.moderate_trace
#print axioms DensityGames.moderate_trace
example : DensityGames.spectral_quadratic_stmt := DensityGames.spectral_quadratic
#print axioms DensityGames.spectral_quadratic
example : DensityGames.trace_reduction_stmt := DensityGames.trace_reduction
#print axioms DensityGames.trace_reduction
example : DensityGames.fourth_from_variance_stmt := DensityGames.fourth_from_variance
#print axioms DensityGames.fourth_from_variance
example : DensityGames.determinant_price_stmt := DensityGames.determinant_price
#print axioms DensityGames.determinant_price
example : DensityGames.uniform_error_stmt := DensityGames.uniform_error
#print axioms DensityGames.uniform_error
example : DensityGames.node_law_stmt := DensityGames.node_law
#print axioms DensityGames.node_law
example : DensityGames.child_majorant_stmt := DensityGames.child_majorant
#print axioms DensityGames.child_majorant
example : DensityGames.contact_stmt := DensityGames.contact
#print axioms DensityGames.contact
example : DensityGames.leaf_lower_stmt := DensityGames.leaf_lower
#print axioms DensityGames.leaf_lower
example : DensityGames.path_budget_stmt := DensityGames.path_budget
#print axioms DensityGames.path_budget
example : DensityGames.leaf_change_stmt := DensityGames.leaf_change
#print axioms DensityGames.leaf_change
example : DensityGames.near_kkt_stmt := DensityGames.near_kkt
#print axioms DensityGames.near_kkt
example : DensityGames.chart_ratio_stmt := DensityGames.chart_ratio
#print axioms DensityGames.chart_ratio
example : DensityGames.chart_log_stmt := DensityGames.chart_log
#print axioms DensityGames.chart_log
example : DensityGames.scalar_trace_kkt_stmt := DensityGames.scalar_trace_kkt
#print axioms DensityGames.scalar_trace_kkt
example : DensityGames.contact_on_support_stmt := DensityGames.contact_on_support
#print axioms DensityGames.contact_on_support
example : DensityGames.bisector_inequality_stmt := DensityGames.bisector_inequality
#print axioms DensityGames.bisector_inequality
example : DensityGames.flat_cost_stmt := DensityGames.flat_cost
#print axioms DensityGames.flat_cost
example : DensityGames.second_design_stmt := DensityGames.second_design
#print axioms DensityGames.second_design
example : DensityGames.constant_design_stmt := DensityGames.constant_design
#print axioms DensityGames.constant_design
example : DensityGames.two_measurements_stmt := DensityGames.two_measurements
#print axioms DensityGames.two_measurements
example : DensityGames.empirical_unity_stmt := DensityGames.empirical_unity
#print axioms DensityGames.empirical_unity
example : DensityGames.empirical_curvature_stmt := DensityGames.empirical_curvature
#print axioms DensityGames.empirical_curvature
example : DensityGames.transverse_information_stmt := DensityGames.transverse_information
#print axioms DensityGames.transverse_information
example : DensityGames.missing_atom_stmt := DensityGames.missing_atom
#print axioms DensityGames.missing_atom
example : DensityGames.fixed_gap_stmt := DensityGames.fixed_gap
#print axioms DensityGames.fixed_gap

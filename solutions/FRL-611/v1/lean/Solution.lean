import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Same-sample least-squares priming

A rectangular array carries all observations in a prefix. Two symmetric
products and one generalized inverse equation certify the preliminary fit.
The refit uses one dual linear system per possible label column. The main
inequality averages over that target column and a new uniform sign vector,
including predictions clipped to the label interval.
-/

open Finset
namespace PrimeFit
noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Block (m n : ℕ) := Fin m → Vec n

def dotR {n : ℕ} (a b : Vec n) : ℝ := ∑ i, a i * b i
def energy {n : ℕ} (a : Vec n) : ℝ := ∑ i, (a i)^2

def col {m n : ℕ} (X : Block m n) (i : Fin n) : Vec m :=
  fun j => X j i

def mm {l m n : ℕ} (X : Block l m) (Y : Block m n) : Block l n :=
  fun i j => ∑ k, X i k * Y k j

def mv {m n : ℕ} (X : Block m n) (v : Vec n) : Vec m :=
  fun r => dotR (X r) v

def corr {m n : ℕ} (X : Block m n) (a : Vec m) : Vec n :=
  fun i => dotR (col X i) a

def sym {n : ℕ} (P : Block n n) : Prop := ∀ i j, P i j = P j i
def diagSum {n : ℕ} (P : Block n n) : ℝ := ∑ i, P i i

def First {t d : ℕ} (X : Block t d) (H : Block d t) : Prop :=
  mm (mm X H) X = X ∧ sym (mm H X) ∧ sym (mm X H)

def dot_comm_stmt : Prop :=
  ∀ {n : ℕ} (a b : Vec n), dotR a b = dotR b a

theorem dot_comm : dot_comm_stmt := by
  intro n a b
  exact sum_congr rfl (fun i _ => mul_comm (a i) (b i))

def energy_pos_stmt : Prop :=
  ∀ {n : ℕ} (x : Vec n), 0 ≤ energy x

theorem energy_pos : energy_pos_stmt := by
  intro n x
  exact sum_nonneg (fun i _ => sq_nonneg (x i))

def single_energy_stmt : Prop :=
  ∀ {n : ℕ} (x : Vec n) (i : Fin n), (x i)^2 ≤ energy x

theorem single_energy : single_energy_stmt := by
  intro n x i
  exact single_le_sum (f := fun j => (x j)^2) (fun j _ => sq_nonneg (x j)) (mem_univ i)

def dot_bound_stmt : Prop :=
  ∀ {n : ℕ} (x y : Vec n), dotR x y ^ 2 ≤ energy x * energy y

theorem dot_bound : dot_bound_stmt := by
  intro n x y
  exact sum_mul_sq_le_sq_mul_sq univ x y

def sum_bound_stmt : Prop :=
  ∀ {n : ℕ} (x : Vec n), (∑ i, x i)^2 ≤ (n : ℝ) * energy x

theorem sum_bound : sum_bound_stmt := by
  intro n x
  simpa [dotR, energy] using dot_bound (fun _ : Fin n => (1 : ℝ)) x

def adjoint_stmt : Prop :=
  ∀ {m n : ℕ} (X : Block m n) (u : Vec m) (v : Vec n),
    dotR (corr X u) v = dotR (mv X v) u

theorem adjoint : adjoint_stmt := by
  intro m n X u v
  simp only [corr, mv, dotR, col, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

def mm_assoc_stmt : Prop :=
  ∀ {a b c d : ℕ} (X : Block a b) (Y : Block b c) (Z : Block c d),
    mm (mm X Y) Z = mm X (mm Y Z)

theorem mm_assoc : mm_assoc_stmt := by
  intro a b c d X Y Z
  funext i j
  simp only [mm, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

def diag_swap_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (H : Block d t),
    diagSum (mm H X) = diagSum (mm X H)

theorem diag_swap : diag_swap_stmt := by
  intro t d X H
  simp only [diagSum, mm]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => mul_comm (H j i) (X i j)))

def projector_entry_stmt : Prop :=
  ∀ {n : ℕ} (P : Block n n), sym P → mm P P = P →
    ∀ i, 0 ≤ P i i ∧ P i i ≤ 1

theorem projector_entry : projector_entry_stmt := by
  intro n P hs hi i
  have he : energy (P i) = P i i := by
    calc
      _ = mm P P i i := by
        unfold energy mm
        refine sum_congr rfl fun j _ => ?_
        rw [hs j i, pow_two]
      _ = P i i := by rw [hi]
  have hp := energy_pos (P i)
  have hd := single_energy (P i) i
  rw [he] at hp hd
  exact ⟨hp, by nlinarith [sq_nonneg (P i i - 1)]⟩

def projection_control_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (H : Block d t), First X H →
    (∀ i, 0 ≤ mm H X i i ∧ mm H X i i ≤ 1) ∧ diagSum (mm H X) ≤ (t : ℝ)

theorem projection_control : projection_control_stmt := by
  intro t d X H f
  have hp : mm (mm H X) (mm H X) = mm H X := by
    rw [mm_assoc H X (mm H X), ← mm_assoc X H X, f.1]
  have hq : mm (mm X H) (mm X H) = mm X H := by
    rw [← mm_assoc (mm X H) X H, f.1]
  refine ⟨projector_entry _ f.2.1 hp, ?_⟩
  rw [diag_swap X H]
  calc
    diagSum (mm X H) ≤ ∑ _ : Fin t, (1 : ℝ) :=
      sum_le_sum (fun i _ => (projector_entry _ f.2.2 hq i).2)
    _ = _ := by simp

def projection_fit_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (H : Block d t), First X H →
    ∀ i, mv X (col (mm H X) i) = col X i ∧ col (mm H X) i = corr X (H i)

theorem projection_fit : projection_fit_stmt := by
  intro t d X H f i
  constructor
  · funext r
    change mm X (mm H X) r i = X r i
    rw [← mm_assoc, f.1]
  · funext j
    change mm H X j i = dotR (col X j) (H i)
    rw [f.2.1 j i, dot_comm]
    rfl

def row_optimal_stmt : Prop :=
  ∀ {m n : ℕ} (X : Block m n) (u : Vec m) (w v : Vec n),
    w = corr X u → mv X w = mv X v →
    energy v = energy w + energy (fun i => v i - w i)

theorem row_optimal : row_optimal_stmt := by
  intro m n X u w v hw he
  have eq : dotR w w = dotR w v := by
    calc
      _ = dotR (mv X w) u := by rw [← adjoint, ← hw]
      _ = dotR (mv X v) u := by rw [he]
      _ = dotR w v := by rw [← adjoint, ← hw]
  have h : energy v + 2 * dotR w w =
      energy w + energy (fun i => v i - w i) + 2 * dotR w v := by
    simp only [energy, dotR, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  linarith

def preliminary_minimum_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (H : Block d t), First X H →
    ∀ i (v : Vec d), mv X v = col X i →
    energy v = energy (col (mm H X) i) +
      energy (fun j => v j - mm H X j i)

theorem preliminary_minimum : preliminary_minimum_stmt := by
  intro t d X H f i v hv
  obtain ⟨he, hw⟩ := projection_fit X H f i
  exact row_optimal X (H i) (col (mm H X) i) v hw (he.trans hv.symm)

def scaled {t d : ℕ} (X : Block t d) (s : Vec d) : Block t d :=
  fun r j => X r j * s j

def coeff {t d : ℕ} (X : Block t d) (s : Vec d) (u : Vec t) : Vec d :=
  fun j => s j * corr X u j

def effective {t d : ℕ} (X : Block t d) (s : Vec d) (u : Vec t) : Vec d :=
  fun j => (s j)^2 * corr X u j

def Solves {t d : ℕ} (X : Block t d) (s : Vec d) (y u : Vec t) (l : ℝ) : Prop :=
  ∀ r, mv X (effective X s u) r + l * u r = y r

def coords_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (s : Vec d) (u : Vec t),
    coeff X s u = corr (scaled X s) u ∧
    mv (scaled X s) (coeff X s u) = mv X (effective X s u)

theorem coords : coords_stmt := by
  intro t d X s u
  constructor
  · funext j
    simp only [coeff, corr, dotR, col, scaled, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    ring
  · funext r
    unfold mv dotR
    refine sum_congr rfl fun j _ => ?_
    simp only [coeff, scaled, effective]
    ring

def zero_minimum_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (s : Vec d) (y u : Vec t),
    Solves X s y u 0 →
    mv (scaled X s) (coeff X s u) = y ∧
    ∀ v, mv (scaled X s) v = y →
      energy v = energy (coeff X s u) + energy (fun j => v j - coeff X s u j)

theorem zero_minimum : zero_minimum_stmt := by
  intro t d X s y u hs
  obtain ⟨hc, hm⟩ := coords X s u
  have he : mv (scaled X s) (coeff X s u) = y := by
    rw [hm]
    funext r
    simpa using hs r
  refine ⟨he, ?_⟩
  intro v hv
  exact row_optimal _ u _ v hc (he.trans hv.symm)

def squaredGap {n : ℕ} (f g : Vec n) : ℝ := energy (fun j => f j - g j)
def cost {t d : ℕ} (A : Block t d) (y : Vec t) (l : ℝ) (v : Vec d) : ℝ :=
  squaredGap (mv A v) y + l * energy v

def residual_gap_stmt : Prop :=
  ∀ {n : ℕ} (f g y u : Vec n) (l : ℝ), (∀ r, g r + l * u r = y r) →
    squaredGap f y + 2*l*dotR f u =
      squaredGap g y + squaredGap f g + 2*l*dotR g u

theorem residual_gap : residual_gap_stmt := by
  intro n f g y u l hs
  simp only [squaredGap, energy, dotR, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← hs j]
  ring

def ridge_gap_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (s : Vec d) (y u : Vec t) (l : ℝ),
    Solves X s y u l → ∀ v,
    cost (scaled X s) y l v =
      cost (scaled X s) y l (coeff X s u) +
      squaredGap (mv (scaled X s) v) (mv (scaled X s) (coeff X s u)) +
      l * squaredGap v (coeff X s u)

theorem ridge_gap : ridge_gap_stmt := by
  intro t d X s y u l h v
  obtain ⟨hc, hm⟩ := coords X s u
  have he : ∀ r, mv (scaled X s) (coeff X s u) r + l * u r = y r := by
    rw [hm]
    exact h
  have hr := residual_gap (mv (scaled X s) v) _ y u l he
  rw [← adjoint, ← adjoint, ← hc] at hr
  have hh : ∀ f g : Vec d, energy f + 2 * dotR g g =
      energy g + squaredGap f g + 2 * dotR g f := by
    intro f g
    simp only [squaredGap, energy, dotR, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  unfold cost
  linear_combination hr + l * hh v (coeff X s u)

def ridge_minimum_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (s : Vec d) (y u : Vec t) (l : ℝ),
    0 ≤ l → Solves X s y u l → ∀ v,
    cost (scaled X s) y l (coeff X s u) ≤ cost (scaled X s) y l v

theorem ridge_minimum : ridge_minimum_stmt := by
  intro t d X s y u l hl hs v
  rw [ridge_gap X s y u l hs v]
  have hp : ∀ {n : ℕ} (f g : Vec n), 0 ≤ squaredGap f g := fun f g =>
    energy_pos (fun j => f j - g j)
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (hp _ _))
    (mul_nonneg hl (hp _ _))

def dual_energy_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (s : Vec d) (y u : Vec t) (l : ℝ),
    Solves X s y u l →
    dotR y u = energy (coeff X s u) + l * energy u

theorem dual_energy : dual_energy_stmt := by
  intro t d X s y u l hs
  calc
    dotR y u = dotR (mv X (effective X s u)) u + l * energy u := by
      simp only [dotR, energy, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      rw [← hs r]
      ring
    _ = _ := by
      rw [← adjoint]
      congr 1
      unfold dotR energy
      refine sum_congr rfl fun j _ => ?_
      simp only [coeff, effective]
      ring

def dual_sum_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (s : Vec d) (u : Vec t),
    ∑ j, coeff X s u j = dotR (mv X s) u

theorem dual_sum : dual_sum_stmt := by
  intro t d X s u
  rw [← adjoint, dot_comm]
  rfl

def scale_bound_stmt : Prop :=
  ∀ E U V l d : ℝ, 0 ≤ d → 0 ≤ l → 0 ≤ U → 0 ≤ V →
    E = U + l*V → E^2 ≤ d*U → 0 ≤ E ∧ E ≤ d

theorem scale_bound : scale_bound_stmt := by
  intro E U V l d hd hl hu hv he hdU
  have e := mul_nonneg hl hv
  have h := mul_nonneg hd e
  have hle : E^2 ≤ d*E := by
    linarith only [hdU, h, congrArg (fun z : ℝ => d*z) he]
  refine ⟨by linarith, ?_⟩
  by_contra! ho
  have hp : 0 < E := hd.trans_lt ho
  nlinarith only [hle, mul_pos hp (sub_pos.mpr ho)]

def joint_bound_stmt : Prop :=
  ∀ E U V l d t q : ℝ, 0 ≤ d → 0 ≤ l → 0 ≤ t → 0 ≤ E →
    E = U + l*V → E^2 ≤ d*U → E^2 ≤ t*V →
    d*t ≤ q^2*(t+d*l) → E ≤ q^2

theorem joint_bound : joint_bound_stmt := by
  intro E U V l d t q hd hl ht hp he hU hV hq
  rcases ht.eq_or_lt with h0 | ht'
  · have h : E^2 ≤ 0 := by simpa [← h0] using hV
    have hz : E = 0 := sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg E))
    exact hz.le.trans (sq_nonneg q)
  have h1 := mul_le_mul_of_nonneg_left hU ht
  have h2 := mul_le_mul_of_nonneg_left hV (mul_nonneg hd hl)
  have h3 : (t+d*l)*E^2 ≤ d*t*E := by
    linear_combination h1 + h2 - d*t*he
  by_contra! ho
  have h4 := h3.trans (mul_le_mul_of_nonneg_right hq hp)
  have h5 : 0 < (t+d*l)*E*(E-q^2) :=
    mul_pos (mul_pos (add_pos_of_pos_of_nonneg ht' (mul_nonneg hd hl))
      ((sq_nonneg q).trans_lt ho)) (sub_pos.mpr ho)
  linarith only [h4,h5]

def box {t d : ℕ} (X : Block t d) : Prop := ∀ r j, (X r j)^2 ≤ 1

def cap {t d : ℕ} (X : Block t d) (l q : ℝ) : Prop :=
  (d : ℝ) ≤ q^2 ∨ (box X ∧ (d : ℝ)*t ≤ q^2*((t : ℝ)+(d : ℝ)*l))

def bounded_dot_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d), box X → ∀ i (u : Vec t),
    (dotR (col X i) u)^2 ≤ (t : ℝ) * energy u

theorem bounded_dot : bounded_dot_stmt := by
  intro t d X hb i u
  have he : energy (col X i) ≤ (t : ℝ) := by
    calc
      _ ≤ ∑ _ : Fin t, (1 : ℝ) := sum_le_sum (fun r _ => hb r i)
      _ = _ := by simp
  exact (dot_bound _ _).trans (mul_le_mul_of_nonneg_right he (energy_pos _))

def dual_cap_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (w : Vec d) (i : Fin d) (u : Vec t) (l q : ℝ),
    mv X w = col X i → Solves X w (col X i) u l → 0 ≤ l → cap X l q →
    0 ≤ dotR (col X i) u ∧ dotR (col X i) u ≤ q^2

theorem dual_cap : dual_cap_stmt := by
  intro t d X w i u l q hw hs hl hq
  have h1 := dual_energy _ _ _ _ _ hs
  have h2 := sum_bound (coeff X w u)
  rw [dual_sum, hw] at h2
  obtain ⟨hp, he⟩ := scale_bound _ _ _ _ _ (Nat.cast_nonneg d) hl
    (energy_pos _) (energy_pos _) h1 h2
  refine ⟨hp, ?_⟩
  rcases hq with h | ⟨hb, h⟩
  · exact he.trans h
  · exact joint_bound _ _ _ _ _ _ _ (Nat.cast_nonneg d) hl (Nat.cast_nonneg t)
      hp h1 h2 (bounded_dot X hb i u) h

def signal_scalar_stmt : Prop :=
  ∀ a E q : ℝ, 0 ≤ a → 0 ≤ q → 0 ≤ E → E ≤ q^2 →
    (a*E)^2 ≤ E → 0 ≤ a^2*E ∧ a^2*E ≤ 1 ∧ a^2*E ≤ q*a

theorem signal_scalar : signal_scalar_stmt := by
  intro a E q ha hq he hb hd
  have hn := mul_nonneg (sq_nonneg a) he
  have hs : (a^2*E)^2 ≤ a^2*E := by
    nlinarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg a)]
  have hf : (a^2*E)^2 ≤ (q*a)^2 := by
    nlinarith only [hs, mul_le_mul_of_nonneg_left hb (sq_nonneg a)]
  refine ⟨hn, by nlinarith only [hs, sq_nonneg (a^2*E-1)], ?_⟩
  by_contra! h
  have hh : 0 < a^2*E + q*a := add_pos_of_pos_of_nonneg
    ((mul_nonneg hq ha).trans_lt h) (mul_nonneg hq ha)
  nlinarith only [hf, mul_pos hh (sub_pos.mpr h)]

def refit {t d : ℕ} (X : Block t d) (H : Block d t) (i : Fin d) (u : Vec t) :=
  effective X (col (mm H X) i) u

def signal_control_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (H : Block d t) (i : Fin d) (u : Vec t) (l q : ℝ),
    First X H → Solves X (col (mm H X) i) (col X i) u l →
    0 ≤ l → 0 ≤ q → cap X l q →
    0 ≤ refit X H i u i ∧ refit X H i u i ≤ 1 ∧ refit X H i u i ≤ q * mm H X i i

theorem signal_control : signal_control_stmt := by
  intro t d X H i u l q h hs hl hq hb
  have ha := ((projection_control X H h).1 i).1
  have hw := (projection_fit X H h i).1
  have he := dual_cap _ _ _ _ _ _ hw hs hl hb
  refine signal_scalar (mm H X i i) (dotR (col X i) u) q ha hq he.1 he.2 ?_
  have hd := single_energy (coeff X (col (mm H X) i) u) i
  have ht := dual_energy _ _ _ _ _ hs
  exact hd.trans ((le_add_of_nonneg_right (mul_nonneg hl (energy_pos u))).trans ht.ge)

def Fits {t d : ℕ} (X : Block t d) (H U : Block d t) (l : Vec d) : Prop :=
  First X H ∧ ∀ i, 0 ≤ l i ∧ Solves X (col (mm H X) i) (col X i) (U i) (l i)

def profile {t d : ℕ} (X : Block t d) (H U : Block d t) : Vec d :=
  fun i => refit X H i (U i) i

def total_signal_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (H U : Block d t) (l : Vec d) (q : ℝ),
    Fits X H U l → 0 ≤ q → (∀ i, cap X (l i) q) →
    (∑ i, profile X H U i) ≤ q * (t : ℝ)

theorem total_signal : total_signal_stmt := by
  intro t d X H U l q hs hq hb
  calc
    _ ≤ ∑ i, q * mm H X i i := by
      refine sum_le_sum fun i _ => ?_
      exact (signal_control X H i (U i) (l i) q hs.1 (hs.2 i).2 (hs.2 i).1 hq (hb i)).2.2
    _ = q * diagSum (mm H X) := by rw [← mul_sum]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (projection_control X H hs.1).2 hq

def mean_obstruction_stmt : Prop :=
  ∀ {d : ℕ} (z : Vec d) (b : ℝ), (∑ i, z i) ≤ b →
    (max 0 ((d : ℝ)-b))^2 ≤ (d : ℝ) * ∑ i, (1-z i)^2

theorem mean_obstruction : mean_obstruction_stmt := by
  intro d z b h
  have he := sum_bound (fun i => 1 - z i)
  have hi : (∑ i, (1 - z i)) = (d : ℝ) - ∑ i, z i := by
    simp [sum_sub_distrib]
  rw [hi] at he
  apply le_trans _ he
  rcases le_total 0 ((d : ℝ) - b) with hp | hp
  · rw [max_eq_right hp]
    exact pow_le_pow_left₀ hp (sub_le_sub_left h _) _
  · rw [max_eq_left hp]
    simpa using sq_nonneg ((d : ℝ) - ∑ i, z i)

def bias_floor_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (H U : Block d t) (l : Vec d) (q : ℝ),
    Fits X H U l → 0 ≤ q → (∀ i, cap X (l i) q) →
    (max 0 ((d : ℝ)-q*t))^2 ≤ (d : ℝ) * ∑ i, (1-profile X H U i)^2

theorem bias_floor : bias_floor_stmt := by
  intro t d X H U l q hs hq hb
  exact mean_obstruction _ _ (total_signal X H U l q hs hq hb)

abbrev Signs (d : ℕ) := Fin d → Bool

def signs {d : ℕ} (x : Signs d) : Vec d :=
  fun j => if x j then 1 else -1

def flipAt {d : ℕ} (i : Fin d) (x : Signs d) : Signs d :=
  fun j => if j = i then !(x j) else x j

def clip (r : ℝ) : ℝ := min 1 (max (-1) r)
def signedScore {d : ℕ} (v : Vec d) (i : Fin d) (x : Signs d) : ℝ :=
  signs x i * dotR (signs x) v

def raw {d : ℕ} (v : Vec d) (i : Fin d) (x : Signs d) : ℝ :=
  (signs x i - dotR (signs x) v)^2

def clipped {d : ℕ} (v : Vec d) (i : Fin d) (x : Signs d) : ℝ :=
  (signs x i - clip (dotR (signs x) v))^2

def flip_involutive_stmt : Prop :=
  ∀ {d : ℕ} (i : Fin d), Function.Involutive (flipAt i)

theorem flip_involutive : flip_involutive_stmt := by
  intro d i x
  funext j
  by_cases h : j = i <;> simp [flipAt, h]

def sign_flip_stmt : Prop :=
  ∀ {d : ℕ} (i : Fin d) (x : Signs d),
    signs (flipAt i x) i = - signs x i ∧ (signs x i)^2 = 1

theorem sign_flip : sign_flip_stmt := by
  intro d i x
  cases h : x i <;> norm_num [signs, flipAt, h]

def pair_score_stmt : Prop :=
  ∀ {d : ℕ} (v : Vec d) (i : Fin d) (x : Signs d),
    signedScore v i x + signedScore v i (flipAt i x) = 2 * v i

theorem pair_score : pair_score_stmt := by
  intro d v i x
  obtain ⟨hf, hs⟩ := sign_flip i x
  unfold signedScore dotR
  rw [hf, mul_sum, mul_sum, ← sum_add_distrib]
  trans ∑ j : Fin d, if j = i then 2 * v i else 0
  · refine sum_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst j
      rw [if_pos rfl, hf]
      linear_combination 2 * v i * hs
    · have he : signs (flipAt i x) j = signs x j := by simp [signs, flipAt, h]
      rw [if_neg h, he]
      ring
  · simp

def clip_odd_stmt : Prop :=
  ∀ a, clip (-a) = -clip a

theorem clip_odd : clip_odd_stmt := by
  intro a
  unfold clip
  rcases le_total a (-1) with ha | ha
  · rw [max_eq_left ha, max_eq_right (by linarith : (-1:ℝ) ≤ -a),
      min_eq_left (by linarith : (1:ℝ) ≤ -a), min_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
    ring
  rcases le_total a 1 with hb | hb
  · rw [max_eq_right ha, max_eq_right (by linarith : (-1:ℝ) ≤ -a),
      min_eq_right hb, min_eq_right (by linarith : -a ≤ 1)]
  · rw [max_eq_right ha, max_eq_left (by linarith : -a ≤ -1),
      min_eq_left hb, min_eq_right (by norm_num : (-1:ℝ) ≤ 1)]

def signed_losses_stmt : Prop :=
  ∀ {d : ℕ} (v : Vec d) (i : Fin d) (x : Signs d),
    raw v i x = (1 - signedScore v i x)^2 ∧
    clipped v i x = (1 - clip (signedScore v i x))^2

theorem signed_losses : signed_losses_stmt := by
  intro d v i x
  unfold raw clipped signedScore
  have h : signs x i = 1 ∨ signs x i = -1 := by
    cases h : x i <;> simp [signs, h]
  rcases h with hp | hn
  · rw [hp, one_mul]
    exact ⟨rfl, rfl⟩
  · rw [hn, neg_one_mul, clip_odd]
    constructor <;> ring

def scalar_pair_stmt : Prop :=
  ∀ a b z : ℝ, a+b=2*z → 0 ≤ z → z ≤ 1 →
    2*(1-z)^2 ≤ (1-a)^2+(1-b)^2 ∧
    2*(1-z)^2 ≤ (1-clip a)^2+(1-clip b)^2

theorem scalar_pair : scalar_pair_stmt := by
  intro a b z h hz hu
  constructor
  · have he : b=2*z-a := by linarith
    rw [he]
    nlinarith [sq_nonneg (a-z)]
  have hs : clip a + clip b ≤ 2*z := by
    rcases le_total a (-1) with ha | ha
    · have h1 : clip a ≤ -1 := (min_le_right _ _).trans (max_le le_rfl ha)
      have h2 : clip b ≤ 1 := min_le_left _ _
      linarith only [h1,h2,hz]
    rcases le_total b (-1) with hb | hb
    · have h1 : clip b ≤ -1 := (min_le_right _ _).trans (max_le le_rfl hb)
      have h2 : clip a ≤ 1 := min_le_left _ _
      linarith only [h1,h2,hz]
    have h1 : clip a ≤ a := (min_le_right _ _).trans (max_le ha le_rfl)
    have h2 : clip b ≤ b := (min_le_right _ _).trans (max_le hb le_rfl)
    linarith only [h,h1,h2]
  have hp := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 2-2*z) (sub_le_sub_left hs 2) 2
  nlinarith only [hp, sq_nonneg (clip a - clip b)]

def pair_obstruction_stmt : Prop :=
  ∀ {d : ℕ} (v : Vec d) (i : Fin d) (x : Signs d), 0 ≤ v i → v i ≤ 1 →
    2*(1-v i)^2 ≤ raw v i x + raw v i (flipAt i x) ∧
    2*(1-v i)^2 ≤ clipped v i x + clipped v i (flipAt i x)

theorem pair_obstruction : pair_obstruction_stmt := by
  intro d v i x hp hu
  rw [(signed_losses v i x).1, (signed_losses v i x).2,
    (signed_losses v i (flipAt i x)).1, (signed_losses v i (flipAt i x)).2]
  exact scalar_pair _ _ _ (pair_score v i x) hp hu

def count (d : ℕ) : ℝ := (Fintype.card (Signs d) : ℝ)

def sum_uniform_stmt : Prop :=
  ∀ {d : ℕ} (f : Signs d → ℝ) (i : Fin d) (b : ℝ),
    (∀ x, b ≤ f x + f (flipAt i x)) → count d * b ≤ 2 * ∑ x, f x

theorem sum_uniform : sum_uniform_stmt := by
  intro d f i b hb
  have he : (∑ x, f (flipAt i x)) = ∑ x, f x :=
    (flip_involutive i).bijective.sum_comp f
  calc
    _ = ∑ _ : Signs d, b := by simp [count]
    _ ≤ ∑ x, (f x + f (flipAt i x)) := sum_le_sum fun x _ => hb x
    _ = _ := by rw [sum_add_distrib, he, two_mul]

def fresh_row_stmt : Prop :=
  ∀ {d : ℕ} (v : Vec d) (i : Fin d), 0 ≤ v i → v i ≤ 1 →
    count d * (1-v i)^2 ≤ ∑ x, raw v i x ∧
    count d * (1-v i)^2 ≤ ∑ x, clipped v i x

theorem fresh_row : fresh_row_stmt := by
  intro d v i hp hu
  constructor
  · have h := sum_uniform (raw v i) i (2*(1-v i)^2)
      (fun x => (pair_obstruction v i x hp hu).1)
    linarith only [h]
  · have h := sum_uniform (clipped v i) i (2*(1-v i)^2)
      (fun x => (pair_obstruction v i x hp hu).2)
    linarith only [h]

def total {t d : ℕ} (X : Block t d) (H U : Block d t)
    (loss : Vec d → Fin d → Signs d → ℝ) : ℝ :=
  ∑ i, ∑ x, loss (refit X H i (U i)) i x

def average_bias_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (H U : Block d t) (l : Vec d) (q : ℝ),
    Fits X H U l → 0 ≤ q → (∀ i, cap X (l i) q) →
    count d * (∑ i, (1-profile X H U i)^2) ≤ total X H U raw ∧
    count d * (∑ i, (1-profile X H U i)^2) ≤ total X H U clipped

theorem average_bias : average_bias_stmt := by
  intro t d X H U l q hs hq hb
  have hi := fun i => signal_control X H i (U i) (l i) q hs.1
    (hs.2 i).2 (hs.2 i).1 hq (hb i)
  have hv := fun i => fresh_row (refit X H i (U i)) i (hi i).1 (hi i).2.1
  rw [mul_sum]
  constructor
  · exact sum_le_sum (fun i _ => (hv i).1)
  · exact sum_le_sum (fun i _ => (hv i).2)

def two_fit_floor_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (H U : Block d t) (l : Vec d) (q : ℝ),
    Fits X H U l → 0 ≤ q → (∀ i, cap X (l i) q) →
    count d * (max 0 ((d : ℝ)-q*t))^2 ≤ (d : ℝ) * total X H U raw ∧
    count d * (max 0 ((d : ℝ)-q*t))^2 ≤ (d : ℝ) * total X H U clipped

theorem two_fit_floor : two_fit_floor_stmt := by
  intro t d X H U l q hs hq hb
  have hc : 0 ≤ count d := by unfold count; positivity
  have hp := mul_le_mul_of_nonneg_left (bias_floor X H U l q hs hq hb) hc
  obtain ⟨ha, he⟩ := average_bias X H U l q hs hq hb
  have hr := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg d)
  have hk := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg d)
  constructor
  · linarith only [hp, hr]
  · linarith only [hp, hk]

def quarter_floor_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (H U : Block d t) (l : Vec d) (q : ℝ),
    0 < (d : ℝ) → Fits X H U l → 0 ≤ q → (∀ i, cap X (l i) q) →
    2*q*t ≤ (d : ℝ) →
    count d * d ≤ 4 * total X H U raw ∧ count d * d ≤ 4 * total X H U clipped

theorem quarter_floor : quarter_floor_stmt := by
  intro t d X H U l q hd hs hq hb ht
  have hc : 0 ≤ count d := by unfold count; positivity
  have he : (d : ℝ)/2 ≤ max 0 ((d : ℝ)-q*t) :=
    (show (d : ℝ)/2 ≤ d-q*t by linarith).trans (le_max_right _ _)
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) hc
  obtain ⟨hr, hk⟩ := two_fit_floor X H U l q hs hq hb
  constructor
  · apply le_of_mul_le_mul_left _ hd
    linarith only [hl,hr]
  · apply le_of_mul_le_mul_left _ hd
    linarith only [hl,hk]

/-! ## Coordinate exchange on a finite trajectory -/

abbrev Paths (T d : ℕ) := Fin T → Signs d

def history {T d : ℕ} (r : Fin T) (p : Paths T d) : Paths r.val d :=
  fun s => p ⟨s.val, s.isLt.trans r.isLt⟩

def samples {t d : ℕ} (p : Paths t d) : Block t d := fun s => signs (p s)

structure Rule (t d : ℕ) where
  first : Paths t d → Block d t
  dual : Paths t d → Block d t
  penalty : Paths t d → Vec d
  fits : ∀ h, Fits (samples h) (first h) (dual h) (penalty h)

abbrev Sequence (T d : ℕ) := (r : Fin T) → Rule r.val d

def family {T d : ℕ} (R : Sequence T d) (r : Fin T) (p : Paths T d) : Block d d :=
  mm ((R r).first (history r p)) (samples (history r p))

def play {T d : ℕ} (R : Sequence T d) (r : Fin T) (p : Paths T d) (i : Fin d) : Vec d :=
  refit (samples (history r p)) ((R r).first (history r p)) i
    ((R r).dual (history r p) i)

def volume (T d : ℕ) : ℝ := (Fintype.card (Paths T d) : ℝ)

def corr_change_stmt : Prop :=
  ∀ {t d : ℕ} (X Y : Block t d) (e : Fin d ≃ Fin d),
    (∀ r j, Y r j = X r (e j)) → ∀ (v : Vec t) (j : Fin d),
    corr Y v j = corr X v (e j)

theorem corr_change : corr_change_stmt := by
  intro t d X Y e he v j
  unfold corr
  have hc : col Y j = col X (e j) := funext (fun r => he r j)
  rw [hc]

def mv_change_stmt : Prop :=
  ∀ {t d : ℕ} (X Y : Block t d) (e : Fin d ≃ Fin d),
    (∀ r j, Y r j = X r (e j)) →
    ∀ (w : Vec d), mv Y (fun j => w (e j)) = mv X w

theorem mv_change : mv_change_stmt := by
  intro t d X Y e he w
  funext r
  unfold mv dotR
  apply Fintype.sum_equiv e
  intro j
  rw [he]

def equivariant_entry_stmt : Prop :=
  ∀ {t d : ℕ} (X Y : Block t d) (H J : Block d t) (e : Fin d ≃ Fin d),
    First X H → First Y J → (∀ r j, Y r j = X r (e j)) →
    ∀ i, mm J Y i i = mm H X (e i) (e i)

theorem equivariant_entry : equivariant_entry_stmt := by
  intro t d X Y H J e hf hg he i
  obtain ⟨ha,hb⟩ := projection_fit X H hf (e i)
  obtain ⟨hc,hd⟩ := projection_fit Y J hg i
  let w : Vec d := fun j => mm H X (e j) (e i)
  have hw : mv Y w = col Y i := by
    have hh : col Y i = col X (e i) := funext (fun r => he r i)
    exact (mv_change X Y e he (col (mm H X) (e i))).trans (ha.trans hh.symm)
  have heq : w = corr Y (H (e i)) := by
    funext j
    rw [corr_change X Y e he]
    exact congrFun hb (e j)
  calc
    mm J Y i i = corr Y (J i) i := congrFun hd i
    _ = dotR (col Y i) (J i) := rfl
    _ = dotR (col (mm J Y) i) w := by rw [hd, adjoint, hw]
    _ = dotR w (col (mm J Y) i) := dot_comm _ _
    _ = dotR (col Y i) (H (e i)) := by rw [heq, adjoint, hc]
    _ = w i := (congrFun heq i).symm
    _ = _ := rfl

def swapInputs {T d : ℕ} (e : Fin d ≃ Fin d) (p : Paths T d) : Paths T d :=
  fun s j => p s (e j)

def input_bijection_stmt : Prop :=
  ∀ {T d : ℕ} (e : Fin d ≃ Fin d), Function.Bijective (swapInputs (T := T) e)

theorem input_bijection : input_bijection_stmt := by
  intro T d e
  have hi : Function.LeftInverse (swapInputs (T := T) e.symm) (swapInputs e) := by
    intro p
    funext r j
    simp [swapInputs]
  have hj : Function.RightInverse (swapInputs (T := T) e.symm) (swapInputs e) := by
    intro p
    funext r j
    simp [swapInputs]
  exact ⟨hi.injective, hj.surjective⟩

def exchange_stmt : Prop :=
  ∀ {T d : ℕ} (R : Sequence T d) (r : Fin T) (i j : Fin d),
    (∑ p, family R r p i i) = ∑ p, family R r p j j

theorem exchange : exchange_stmt := by
  intro T d R r i j
  let e := Equiv.swap i j
  have h : ∀ p : Paths T d, family R r (swapInputs e p) i i = family R r p j j := by
    intro p
    have eq := equivariant_entry _ _ _ _ e ((R r).fits (history r p)).1
      ((R r).fits (history r (swapInputs e p))).1 (fun _ _ => rfl) i
    have ej : e i = j := Equiv.swap_apply_left i j
    rw [ej] at eq
    exact eq
  calc
    _ = ∑ p, family R r (swapInputs e p) i i :=
      ((input_bijection (T := T) e).sum_comp (fun p => family R r p i i)).symm
    _ = _ := sum_congr rfl fun p _ => h p

def leverage_sum_stmt : Prop :=
  ∀ {T d : ℕ} (R : Sequence T d) (r : Fin T) (i : Fin d),
    (d : ℝ) * (∑ p, family R r p i i) ≤ volume T d * (r.val : ℝ)

theorem leverage_sum : leverage_sum_stmt := by
  intro T d R r i
  calc
    _ = ∑ _ : Fin d, ∑ p, family R r p i i := by simp
    _ = ∑ j, ∑ p, family R r p j j :=
      sum_congr rfl fun j _ => exchange R r i j
    _ = ∑ p, diagSum (family R r p) := by unfold diagSum; rw [sum_comm]
    _ ≤ ∑ _ : Paths T d, (r.val : ℝ) := by
      refine sum_le_sum fun p _ => ?_
      exact (projection_control _ _ ((R r).fits (history r p)).1).2
    _ = _ := by simp [volume]

def flipRow {T d : ℕ} (r : Fin T) (i : Fin d) (p : Paths T d) : Paths T d :=
  fun s => if s = r then flipAt i (p s) else p s

def flip_row_info_stmt : Prop :=
  ∀ {T d : ℕ} (r : Fin T) (i : Fin d),
    Function.Involutive (flipRow r i) ∧ ∀ p,
    history r (flipRow r i p) = history r p ∧ flipRow r i p r = flipAt i (p r)

theorem flip_row_info : flip_row_info_stmt := by
  intro T d r i
  constructor
  · intro p
    funext s
    by_cases h : s = r
    · simp only [flipRow, if_pos h]
      exact flip_involutive i (p s)
    · simp only [flipRow, if_neg h]
  · intro p
    constructor
    · funext s
      have hn : (⟨s.val, s.isLt.trans r.isLt⟩ : Fin T) ≠ r := by
        intro he
        exact (Nat.ne_of_lt s.isLt) (congrArg Fin.val he)
      simp only [history, flipRow, if_neg hn]
    · simp [flipRow]

def prediction_past_stmt : Prop :=
  ∀ {T d : ℕ} (R : Sequence T d) (r : Fin T) (i : Fin d) (p : Paths T d),
    play R r (flipRow r i p) i = play R r p i

theorem prediction_past : prediction_past_stmt := by
  intro T d R r i p
  unfold play
  rw [((flip_row_info r i).2 p).1]

def bounded_at_stmt : Prop :=
  ∀ {T d : ℕ} (R : Sequence T d) (r : Fin T) (i : Fin d) (p : Paths T d) (q : ℝ),
    0 ≤ q → cap (samples (history r p)) ((R r).penalty (history r p) i) q →
    0 ≤ play R r p i i ∧ play R r p i i ≤ 1 ∧ play R r p i i ≤ q * family R r p i i

theorem bounded_at : bounded_at_stmt := by
  intro T d R r i p q hq hb
  have hf := (R r).fits (history r p)
  exact signal_control _ _ _ _ _ _ hf.1 (hf.2 i).2 (hf.2 i).1 hq hb

def paid {T d : ℕ} (R : Sequence T d) (r : Fin T) (i : Fin d)
    (loss : Vec d → Fin d → Signs d → ℝ) (p : Paths T d) : ℝ :=
  loss (play R r p i) i (p r)

def path_repeat_stmt : Prop :=
  ∀ {T d : ℕ} (r : Fin T) (i : Fin d) (f g : Paths T d → ℝ),
    (∀ p, f p ≤ g p + g (flipRow r i p)) → (∑ p, f p) ≤ 2 * ∑ p, g p

theorem path_repeat : path_repeat_stmt := by
  intro T d r i f g h
  have he : (∑ p, g (flipRow r i p)) = ∑ p, g p :=
    (flip_row_info r i).1.bijective.sum_comp g
  calc
    _ ≤ ∑ p, (g p + g (flipRow r i p)) := sum_le_sum (fun p _ => h p)
    _ = _ := by rw [sum_add_distrib, he, two_mul]

def path_pairs_stmt : Prop :=
  ∀ {T d : ℕ} (R : Sequence T d) (r : Fin T) (i : Fin d),
    (∀ p, 0 ≤ play R r p i i ∧ play R r p i i ≤ 1) →
    (∑ p, (1-play R r p i i)^2) ≤ ∑ p, paid R r i raw p ∧
    (∑ p, (1-play R r p i i)^2) ≤ ∑ p, paid R r i clipped p

theorem path_pairs : path_pairs_stmt := by
  intro T d R r i h
  have hp : ∀ p : Paths T d,
      2*(1-play R r p i i)^2 ≤ paid R r i raw p + paid R r i raw (flipRow r i p) ∧
      2*(1-play R r p i i)^2 ≤ paid R r i clipped p + paid R r i clipped (flipRow r i p) := by
    intro p
    unfold paid
    rw [prediction_past, ((flip_row_info r i).2 p).2]
    exact pair_obstruction _ _ _ (h p).1 (h p).2
  constructor
  · have h1 := path_repeat r i (fun p => 2*(1-play R r p i i)^2)
      (paid R r i raw) (fun p => (hp p).1)
    rw [← mul_sum] at h1
    linarith only [h1]
  · have h1 := path_repeat r i (fun p => 2*(1-play R r p i i)^2)
      (paid R r i clipped) (fun p => (hp p).2)
    rw [← mul_sum] at h1
    linarith only [h1]

def average_gap_stmt : Prop :=
  ∀ {T d : ℕ} (z : Paths T d → ℝ),
    2 * (∑ p, z p) ≤ volume T d → volume T d ≤ 4 * ∑ p, (1-z p)^2

theorem average_gap : average_gap_stmt := by
  intro T d z hz
  have h : (∑ p, (3-4*z p)) ≤ ∑ p, 4*(1-z p)^2 := by
    exact sum_le_sum fun p _ => by nlinarith [sq_nonneg (2 * z p - 1)]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at h
  have he : (∑ _ : Paths T d, (3:ℝ)) = volume T d * 3 := by simp [volume]
  rw [he] at h
  linarith only [h,hz]

def prefix_cost_stmt : Prop :=
  ∀ {T d : ℕ} (R : Sequence T d) (r : Fin T) (i : Fin d) (q : ℝ),
    0 ≤ q → (∀ p, cap (samples (history r p)) ((R r).penalty (history r p) i) q) →
    2*q*r.val ≤ (d : ℝ) →
    volume T d ≤ 4 * (∑ p, paid R r i raw p) ∧
    volume T d ≤ 4 * (∑ p, paid R r i clipped p)

theorem prefix_cost : prefix_cost_stmt := by
  intro T d R r i q hq hb ht
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hv : 0 ≤ volume T d := by unfold volume; positivity
  have hp := fun p => bounded_at R r i p q hq (hb p)
  have hu : (∑ p, play R r p i i) ≤ q * (∑ p, family R r p i i) := by
    rw [mul_sum]
    exact sum_le_sum (fun p _ => (hp p).2.2)
  have ha : 2 * (∑ p, play R r p i i) ≤ volume T d := by
    apply le_of_mul_le_mul_left _ hd
    have h1 := mul_le_mul_of_nonneg_left hu hd.le
    have h2 := mul_le_mul_of_nonneg_left (leverage_sum R r i) hq
    have h3 := mul_le_mul_of_nonneg_left ht hv
    linarith only [h1,h2,h3]
  have h4 := average_gap (fun p => play R r p i i) ha
  obtain ⟨hr, hc⟩ := path_pairs R r i (fun p => ⟨(hp p).1, (hp p).2.1⟩)
  constructor <;> linarith only [h4,hr,hc]

def Threshold {T d : ℕ} (R : Sequence T d) (i : Fin d) : Prop :=
  4*(T : ℝ)^2 ≤ (d : ℝ) ∨
  ∃ b : ℝ, 0 < b ∧ 4*(T : ℝ)^3 ≤ b * (d : ℝ)^2 ∧
    ∀ (r : Fin T) (h : Paths r.val d), b ≤ (R r).penalty h i

def samples_box_stmt : Prop :=
  ∀ {t d : ℕ} (p : Paths t d), box (samples p)

theorem samples_box : samples_box_stmt := by
  intro t d p r j
  exact (sign_flip j (p r)).2.le

def choose_cap_stmt : Prop :=
  ∀ {T d : ℕ} (R : Sequence T d) (i : Fin d), Threshold R i →
    ∃ q : ℝ, 0 ≤ q ∧ 2*q*T ≤ (d : ℝ) ∧
      ∀ (r : Fin T) (h : Paths r.val d), cap (samples h) ((R r).penalty h i) q

theorem choose_cap : choose_cap_stmt := by
  intro T d R i h
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have ht : 0 ≤ (T : ℝ) := Nat.cast_nonneg _
  rcases h with h | ⟨b, hb, hT, hp⟩
  · let q := Real.sqrt d
    have he : q^2 = (d : ℝ) := Real.sq_sqrt hd
    have hu : (2*q*T)^2 ≤ (d : ℝ)^2 := by
      calc
        _ = 4 * (T : ℝ)^2 * q^2 := by ring
        _ ≤ (d : ℝ) * q^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
        _ = _ := by rw [he, pow_two]
    exact ⟨q, Real.sqrt_nonneg _, le_of_sq_le_sq hu hd, fun _ _ => Or.inl he.ge⟩
  · let q := Real.sqrt ((T : ℝ)/b)
    have hq : 0 ≤ q := Real.sqrt_nonneg _
    have he : q^2 * b = (T : ℝ) := by
      rw [show q^2 = (T : ℝ)/b from Real.sq_sqrt (div_nonneg ht hb.le)]
      exact div_mul_cancel₀ _ hb.ne'
    have hu : (2*q*T)^2 ≤ (d : ℝ)^2 := by
      apply le_of_mul_le_mul_left _ hb
      calc
        _ = 4 * (T : ℝ)^2 * (q^2 * b) := by ring
        _ = 4 * (T : ℝ)^3 := by rw [he]; ring
        _ ≤ _ := hT
    refine ⟨q, hq, le_of_sq_le_sq hu hd, ?_⟩
    intro r p
    refine Or.inr ⟨samples_box _, ?_⟩
    have hr : (r.val : ℝ) ≤ T := by exact_mod_cast r.isLt.le
    calc
      (d : ℝ)*r.val ≤ d*(T : ℝ) := mul_le_mul_of_nonneg_left hr hd
      _ = q^2 * ((d : ℝ)*b) := by rw [← he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (hp r p) hd).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
        (sq_nonneg _)

def cumulative {T d : ℕ} (R : Sequence T d) (i : Fin d)
    (loss : Vec d → Fin d → Signs d → ℝ) (p : Paths T d) : ℝ :=
  ∑ r, paid R r i loss p

def add_rounds_stmt : Prop :=
  ∀ {T d : ℕ} (R : Sequence T d) (i : Fin d)
    (loss : Vec d → Fin d → Signs d → ℝ) (b : ℝ),
    (∀ r, volume T d ≤ b * ∑ p, paid R r i loss p) →
    (T : ℝ)*volume T d ≤ b * ∑ p, cumulative R i loss p

theorem add_rounds : add_rounds_stmt := by
  intro T d R i loss b h
  calc
    _ = ∑ _ : Fin T, volume T d := by simp
    _ ≤ ∑ r, b * ∑ p, paid R r i loss p := sum_le_sum fun r _ => h r
    _ = _ := by
      rw [← mul_sum, sum_comm]
      rfl

def expected_sign_loss_stmt : Prop :=
  ∀ {T d : ℕ} (R : Sequence T d) (i : Fin d), Threshold R i →
    (T : ℝ)*volume T d ≤ 4 * ∑ p, cumulative R i raw p ∧
    (T : ℝ)*volume T d ≤ 4 * ∑ p, cumulative R i clipped p

theorem expected_sign_loss : expected_sign_loss_stmt := by
  intro T d R i ht
  obtain ⟨q, hq, hT, hc⟩ := choose_cap R i ht
  have hw : ∀ r : Fin T, 2*q*r.val ≤ (d : ℝ) := by
    intro r
    have hr : (r.val : ℝ) ≤ T := by exact_mod_cast r.isLt.le
    exact (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2*q)).trans hT
  have all := fun r => prefix_cost R r i q hq (fun p => hc r (history r p)) (hw r)
  exact ⟨add_rounds R i raw 4 (fun r => (all r).1),
    add_rounds R i clipped 4 (fun r => (all r).2)⟩

def clip_budget_stmt : Prop :=
  ∀ {d : ℕ} (v : Vec d) (i : Fin d) (x : Signs d), clipped v i x ≤ 4

theorem clip_budget : clip_budget_stmt := by
  intro d v i x
  rw [(signed_losses v i x).2]
  have hl : -1 ≤ clip (signedScore v i x) :=
    le_min (by norm_num) (le_max_left _ _)
  have hu : clip (signedScore v i x) ≤ 1 := min_le_left _ _
  have hs : 0 ≤ 1 - clip (signedScore v i x) := sub_nonneg.mpr hu
  have hb : 1 - clip (signedScore v i x) ≤ 2 := by linarith
  exact (pow_le_pow_left₀ hs hb 2).trans (by norm_num)

def clip_total_stmt : Prop :=
  ∀ {T d : ℕ} (R : Sequence T d) (i : Fin d) (p : Paths T d),
    cumulative R i clipped p ≤ 4 * (T : ℝ)

theorem clip_total : clip_total_stmt := by
  intro T d R i p
  calc
    _ ≤ ∑ _ : Fin T, (4 : ℝ) := sum_le_sum fun r _ => clip_budget (play R r p i) i (p r)
    _ = _ := by simp [mul_comm]

def high {T d : ℕ} (R : Sequence T d) (i : Fin d) : Finset (Paths T d) :=
  univ.filter (fun p => (T : ℝ) ≤ 8 * cumulative R i clipped p)

def count_bad_stmt : Prop :=
  ∀ {T d : ℕ} (R : Sequence T d) (i : Fin d),
    8 * (∑ p, cumulative R i clipped p) ≤
    (T : ℝ) * volume T d + 31 * (T : ℝ) * (high R i).card

theorem count_bad : count_bad_stmt := by
  intro T d R i
  calc
    _ = ∑ p, 8 * cumulative R i clipped p := by rw [mul_sum]
    _ ≤ ∑ p, ((T : ℝ) + if (T : ℝ) ≤ 8 * cumulative R i clipped p
        then 31 * (T : ℝ) else 0) := by
      refine sum_le_sum fun p _ => ?_
      split
      · linarith only [clip_total R i p]
      · rename_i hn
        linarith only [hn]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter]
      simp only [high, volume, sum_const, card_univ, nsmul_eq_mul]
      ring

def sign_obstruction_stmt : Prop :=
  ∀ {T d : ℕ} (R : Sequence T d) (i : Fin d), 0 < T → Threshold R i →
    ((T : ℝ)*volume T d ≤ 4 * ∑ p, cumulative R i raw p) ∧
    ((T : ℝ)*volume T d ≤ 4 * ∑ p, cumulative R i clipped p) ∧
    volume T d ≤ 31 * ((high R i).card : ℝ)

theorem sign_obstruction : sign_obstruction_stmt := by
  intro T d R i ht hb
  obtain ⟨hr, hc⟩ := expected_sign_loss R i hb
  refine ⟨hr, hc, ?_⟩
  have hp : 0 < (T : ℝ) := by exact_mod_cast ht
  apply le_of_mul_le_mul_left _ hp
  linarith only [count_bad R i, hc]

/-! ## Existence of the two fits

The covariance plus a nonnegative scalar acts injectively on the column
space, hence surjectively. This also handles dependent and zero columns.
-/

def op {t d : ℕ} (X : Block t d) : Vec d →ₗ[ℝ] Vec t where
  toFun := mv X
  map_add' := by
    intro u v
    funext r
    simp only [mv, dotR, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' := by
    intro a v
    funext r
    simp only [mv, dotR, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring

def tr {m n : ℕ} (X : Block m n) : Block n m :=
  fun i j => X j i

def gram {t d : ℕ} (X : Block t d) (l : ℝ) : Vec t →ₗ[ℝ] Vec t :=
  (op X).comp (op (tr X)) + l • LinearMap.id

def gram_eval_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (l : ℝ) (u : Vec t) (j : Fin t),
    gram X l u j = mv X (corr X u) j + l * u j

theorem gram_eval : gram_eval_stmt := by
  intro t d X l u j
  rfl

def energy_zero_stmt : Prop :=
  ∀ {n : ℕ} (v : Vec n), energy v ≤ 0 → v = 0

theorem energy_zero : energy_zero_stmt := by
  intro n v h
  funext i
  exact sq_eq_zero_iff.mp (le_antisymm ((single_energy v i).trans h) (sq_nonneg _))

def gram_energy_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (l : ℝ) (u : Vec t),
    dotR (gram X l u) u = energy (corr X u) + l * energy u

theorem gram_energy : gram_energy_stmt := by
  intro t d X l u
  calc
    _ = dotR (mv X (corr X u)) u + l * energy u := by
      simp only [dotR, energy, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [gram_eval X l u j]
      ring
    _ = _ := by rw [← adjoint]; simp only [dotR, energy, pow_two]

def range_zero_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (l : ℝ), 0 ≤ l →
    ∀ u ∈ LinearMap.range (op X), gram X l u = 0 → u = 0

theorem range_zero : range_zero_stmt := by
  intro t d X l hl u hu hz
  have he := gram_energy X l u
  rw [hz] at he
  have h0 : dotR (0 : Vec t) u = 0 := by simp [dotR]
  have hp : 0 ≤ l * energy u := mul_nonneg hl (energy_pos _)
  have hc := energy_zero (corr X u) (by linarith only [h0,he,hp])
  obtain ⟨v,hv⟩ := hu
  change mv X v = u at hv
  have h1 := adjoint X u v
  rw [hc, hv] at h1
  have h2 : energy u = 0 := by
    simpa [dotR, energy, pow_two] using h1.symm
  exact energy_zero _ h2.le

def range_solve_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (l : ℝ), 0 ≤ l →
    ∀ y ∈ LinearMap.range (op X), ∃ u ∈ LinearMap.range (op X), gram X l u = y

theorem range_solve : range_solve_stmt := by
  intro t d X l hl y hy
  let S := LinearMap.range (op X)
  have hm : ∀ u ∈ S, gram X l u ∈ S := by
    intro u hu
    have hv : mv X (corr X u) ∈ S := ⟨corr X u, rfl⟩
    exact S.add_mem hv (S.smul_mem l hu)
  let f : S →ₗ[ℝ] S := (gram X l).restrict hm
  have hin : Function.Injective f := by
    intro u v huv
    have he : f (u-v) = 0 := by rw [map_sub, huv, sub_self]
    have hz : gram X l (u-v).val = 0 := congrArg Subtype.val he
    have ht : u-v = 0 := Subtype.ext (range_zero X l hl _ (u-v).property hz)
    exact sub_eq_zero.mp ht
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hin (⟨y, hy⟩ : S)
  exact ⟨v.val, v.property, congrArg Subtype.val hv⟩

def column_range_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (i : Fin d), col X i ∈ LinearMap.range (op X)

theorem column_range : column_range_stmt := by
  intro t d X i
  refine ⟨fun j => if i = j then 1 else 0, ?_⟩
  funext r
  simp [op, mv, dotR, col]

def transpose_mul_stmt : Prop :=
  ∀ {m n k : ℕ} (X : Block m n) (Y : Block n k),
    tr (mm X Y) = mm (tr Y) (tr X)

theorem transpose_mul : transpose_mul_stmt := by
  intro m n k X Y
  funext i j
  change (∑ r, X j r * Y r i) = ∑ r, Y r i * X j r
  refine sum_congr rfl fun r _ => ?_
  exact mul_comm _ _

def transpose_twice_stmt : Prop :=
  ∀ {m n : ℕ} (X : Block m n), tr (tr X) = X

theorem transpose_twice : transpose_twice_stmt := by
  intro m n X
  rfl

def symmetric_gram_stmt : Prop :=
  ∀ {n : ℕ} (Q : Block n n), mm (tr Q) Q = tr Q → tr Q = Q

theorem symmetric_gram : symmetric_gram_stmt := by
  intro n Q h
  have hh := congrArg tr h
  rw [transpose_mul, transpose_twice] at hh
  exact h.symm.trans hh

def lift_normal_stmt : Prop :=
  ∀ {m n : ℕ} (A : Block m n),
    ∃ G : Block n n, mm A (mm (tr A) (mm A G)) = A

theorem lift_normal : lift_normal_stmt := by
  intro m n A
  have he : ∀ i : Fin n, ∃ v : Vec n, gram A 0 (mv A v) = col A i := by
    intro i
    obtain ⟨u, ⟨v,hv⟩, hu⟩ := range_solve A 0 le_rfl _ (column_range A i)
    exact ⟨v, by rw [show mv A v = u from hv, hu]⟩
  choose g hg using he
  refine ⟨fun j i => g i j, ?_⟩
  funext r i
  have hr := congrFun (hg i) r
  rw [gram_eval, zero_mul, add_zero] at hr
  exact hr

def first_exists_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d), ∃ H : Block d t, First X H

theorem first_exists : first_exists_stmt := by
  intro t d X
  obtain ⟨G,hg⟩ := lift_normal (tr X)
  rw [transpose_twice] at hg
  let H := mm (tr X) G
  change mm (tr X) (mm X H) = tr X at hg
  have hq : tr (mm X H) = mm X H := by
    apply symmetric_gram
    rw [transpose_mul X H, mm_assoc, hg]
  have hf := congrArg tr hg
  rw [transpose_mul (tr X) (mm X H), hq, transpose_twice] at hf
  have hp : tr (mm H X) = mm H X := by
    apply symmetric_gram
    have hh : tr H = mm (tr G) X := by
      unfold H
      rw [transpose_mul, transpose_twice]
    rw [transpose_mul H X, hh, ← mm_assoc (tr X) (tr G) X]
    rw [mm_assoc _ X (mm H X), ← mm_assoc X H X, hf]
  refine ⟨H, hf, ?_, ?_⟩
  · intro i j
    exact congrFun (congrFun hp j) i
  · intro i j
    exact congrFun (congrFun hq j) i

def scaled_solve_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (s : Vec d) (y : Vec t) (l : ℝ),
    mv X s = y → 0 ≤ l → ∃ u : Vec t, Solves X s y u l

theorem scaled_solve : scaled_solve_stmt := by
  intro t d X s y l he hl
  have hy : y ∈ LinearMap.range (op (scaled X s)) := by
    refine ⟨fun _ => 1, ?_⟩
    change mv (scaled X s) (fun _ => 1) = y
    rw [← he]
    funext r
    simp [mv, dotR, scaled]
  obtain ⟨u, _, hu⟩ := range_solve _ _ hl _ hy
  refine ⟨u, ?_⟩
  intro r
  have hr := congrFun hu r
  rw [gram_eval, ← (coords X s u).1, (coords X s u).2] at hr
  exact hr

def fits_exist_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (l : Vec d), (∀ i, 0 ≤ l i) →
    ∃ H U : Block d t, Fits X H U l

theorem fits_exist : fits_exist_stmt := by
  intro t d X l hl
  obtain ⟨H,hH⟩ := first_exists X
  have he := fun i => scaled_solve X (col (mm H X) i) (col X i) (l i)
    (projection_fit X H hH i).1 (hl i)
  choose U hu using he
  exact ⟨H, U, hH, fun i => ⟨hl i, hu i⟩⟩

def policies_exist_stmt : Prop :=
  ∀ (T d : ℕ) (l : (r : Fin T) → Paths r.val d → Vec d),
    (∀ r h i, 0 ≤ l r h i) → ∃ R : Sequence T d, ∀ r, (R r).penalty = l r

theorem policies_exist : policies_exist_stmt := by
  intro T d l hl
  have he : ∀ r : Fin T, ∃ f : Rule r.val d, f.penalty = l r := by
    intro r
    have hm := fun h => fits_exist (samples h) (l r h) (hl r h)
    choose H U hU using hm
    exact ⟨⟨H, U, l r, hU⟩, rfl⟩
  choose R hR using he
  exact ⟨R, hR⟩

/-! ## Pointwise optimality of a score cutoff -/

def basis {d : ℕ} (i : Fin d) : Vec d := fun j => if i = j then 1 else 0

def errVec {d : ℕ} (i : Fin d) (v : Vec d) : Vec d := fun j => basis i j - v j

def risk {d : ℕ} (i : Fin d) (v : Vec d) : ℝ := energy (errVec i v)

def cut {d : ℕ} (z : Vec d) (i : Fin d) : Vec d :=
  fun j => if |z i| ≤ |z j| then 1 else 0

def ordered {d : ℕ} (z s : Vec d) : Prop :=
  ∀ i j, |z i| ≤ |z j| → (s i)^2 ≤ (s j)^2

def basis_dot_stmt : Prop :=
  ∀ {d : ℕ} (i : Fin d) (v w : Vec d), dotR (errVec i v) w = w i - dotR v w

theorem basis_dot : basis_dot_stmt := by
  intro d i v w
  unfold errVec dotR
  simp [basis, sub_mul, sum_sub_distrib]

def residual_orthogonal_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (n : Vec d), mv X n = 0 →
    ∀ (s : Vec d) (u : Vec t), (∀ j, n j ≠ 0 → (s j)^2 = (1:ℝ)) →
    dotR (effective X s u) n = 0

theorem residual_orthogonal : residual_orthogonal_stmt := by
  intro t d X n hn s u hs
  calc
    _ = dotR (corr X u) n := by
      unfold dotR effective
      refine sum_congr rfl fun j _ => ?_
      by_cases h : n j = 0
      · simp [h]
      · rw [hs j h, one_mul]
    _ = 0 := by rw [adjoint, hn]; simp [dotR]

def certificate {d : ℕ} (s n : Vec d) (i : Fin d) : Vec d :=
  fun j => if (s j)^2 = 0 then n j else (s i)^2 * n j / (s j)^2

def certificate_scalar_stmt : Prop :=
  ∀ a b x : ℝ, 0 ≤ a → 0 ≤ b → (x ≠ 0 → a ≤ b) →
    let y := if b = 0 then x else a * x / b
    b*y = a*x ∧ y^2 ≤ x^2

theorem certificate_scalar : certificate_scalar_stmt := by
  intro a b x ha hb ho
  by_cases hx : x = 0
  · simp [hx]
  have he := ho hx
  by_cases hz : b = 0
  · have h0 : a = 0 := le_antisymm (he.trans hz.le) ha
    simp [hz, h0]
  have hp : 0 < b := lt_of_le_of_ne hb (Ne.symm hz)
  dsimp only
  rw [if_neg hz]
  constructor
  · exact mul_div_cancel₀ _ hz
  · rw [div_pow, div_le_iff₀ (pow_pos hp 2), mul_pow, mul_comm (x^2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha he 2) (sq_nonneg _)

def certificate_laws_stmt : Prop :=
  ∀ {d : ℕ} (s n : Vec d) (i : Fin d),
    (∀ j, n j ≠ 0 → (s i)^2 ≤ (s j)^2) →
    certificate s n i i = n i ∧ energy (certificate s n i) ≤ energy n ∧
    ∀ j, (s j)^2 * certificate s n i j = (s i)^2 * n j

theorem certificate_laws : certificate_laws_stmt := by
  intro d s n i ho
  have h := fun j => certificate_scalar _ _ _ (sq_nonneg (s i)) (sq_nonneg (s j)) (ho j)
  refine ⟨?_, sum_le_sum (fun j _ => (h j).2), fun j => (h j).1⟩
  unfold certificate
  split
  · rfl
  · rename_i hi
    exact mul_div_cancel_left₀ _ hi

def certificate_test_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (s n : Vec d) (i : Fin d),
    mv X n = 0 → (∀ j, n j ≠ 0 → (s i)^2 ≤ (s j)^2) →
    ∀ u, dotR (errVec i (effective X s u)) (certificate s n i) = n i

theorem certificate_test : certificate_test_stmt := by
  intro t d X s n i hn ho u
  obtain ⟨hc, _, he⟩ := certificate_laws s n i ho
  have h : dotR (effective X s u) (certificate s n i) = (s i)^2 * dotR (corr X u) n := by
    unfold dotR effective
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    linear_combination corr X u j * he j
  rw [basis_dot, hc, h, adjoint, hn]
  simp [dotR]

def null_lower_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (s n : Vec d) (i : Fin d),
    mv X n = 0 → n i = energy n →
    (∀ j, n j ≠ 0 → (s i)^2 ≤ (s j)^2) →
    ∀ u, energy n ≤ risk i (effective X s u)

theorem null_lower : null_lower_stmt := by
  intro t d X s n i hn hi ho u
  have hh := dot_bound (errVec i (effective X s u)) (certificate s n i)
  rw [certificate_test X s n i hn ho u, hi] at hh
  have he := hh.trans (mul_le_mul_of_nonneg_left (certificate_laws s n i ho).2.1
    (energy_pos _))
  unfold risk
  by_contra! hc
  have hp : 0 < energy n := (energy_pos _).trans_lt hc
  nlinarith only [he, mul_pos (sub_pos.mpr hc) hp]

def cutoff_valid_stmt : Prop :=
  ∀ {d : ℕ} (z : Vec d) (i : Fin d), ordered z (cut z i) ∧ cut z i i = 1

theorem cutoff_valid : cutoff_valid_stmt := by
  intro d z i
  refine ⟨?_, by simp [cut]⟩
  intro j k h
  by_cases hj : |z i| ≤ |z j|
  · simp [cut, hj, hj.trans h]
  · rw [cut, if_neg hj]
    exact le_trans (by norm_num : (0:ℝ)^2 ≤ 0) (sq_nonneg (cut z i k))

def cutoff_solves_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (z : Vec d) (i : Fin d),
    ∃ u, Solves X (cut z i) (col X i) u 0

theorem cutoff_solves : cutoff_solves_stmt := by
  intro t d X z i
  have hp := column_range (scaled X (cut z i)) i
  have hc : col (scaled X (cut z i)) i = col X i := by
    funext r
    simp [col, scaled, (cutoff_valid z i).2]
  rw [hc] at hp
  obtain ⟨u,_,hu⟩ := range_solve _ 0 le_rfl _ hp
  refine ⟨u, ?_⟩
  intro r
  have hr := congrFun hu r
  rw [gram_eval, ← (coords X (cut z i) u).1, (coords X (cut z i) u).2] at hr
  exact hr

def cutoff_residual_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (z : Vec d) (i : Fin d) (u : Vec t),
    Solves X (cut z i) (col X i) u 0 →
    let n := errVec i (effective X (cut z i) u)
    mv X n = 0 ∧ n i = energy n ∧ ∀ j, n j ≠ 0 → |z i| ≤ |z j|

theorem cutoff_residual : cutoff_residual_stmt := by
  intro t d X z i u hu
  let v := effective X (cut z i) u
  let n := errVec i v
  have hn : mv X n = 0 := by
    funext r
    have he : mv X v r = X r i := by
      simpa [v,col] using hu r
    have hb : mv X (basis i) r = X r i := by simp [mv, dotR, basis]
    change mv X (errVec i v) r = 0
    simpa [mv, errVec, dotR, mul_sub, sum_sub_distrib] using sub_eq_zero.mpr (hb.trans he.symm)
  have hs : ∀ j, n j ≠ 0 → |z i| ≤ |z j| := by
    intro j hj
    by_contra h
    have hij : i ≠ j := by
      intro he
      subst j
      exact h le_rfl
    apply hj
    simp [n, v, errVec, basis, hij, effective, cut, h]
  have hz : dotR v n = 0 := by
    apply residual_orthogonal X n hn (cut z i) u
    intro j hj
    simp [cut, hs j hj]
  have he : dotR n n = n i := by
    have ht := basis_dot i v n
    rw [hz, sub_zero] at ht
    exact ht
  refine ⟨hn, ?_, hs⟩
  change n i = energy n
  simpa only [dotR, energy, pow_two] using he.symm

def rank_optimum_stmt : Prop :=
  ∀ {t d : ℕ} (X : Block t d) (z : Vec d) (i : Fin d),
    ordered z (cut z i) ∧
    ∃ u : Vec t, Solves X (cut z i) (col X i) u 0 ∧
      ∀ (s : Vec d) (a : Vec t), ordered z s →
        risk i (effective X (cut z i) u) ≤ risk i (effective X s a)

theorem rank_optimum : rank_optimum_stmt := by
  intro t d X z i
  obtain ⟨u, hu⟩ := cutoff_solves X z i
  obtain ⟨hn, hi, hs⟩ := cutoff_residual X z i u hu
  refine ⟨(cutoff_valid z i).1, u, hu, ?_⟩
  intro s a ho
  exact null_lower X s _ i hn hi (fun j hj => ho i j (hs j hj)) a

end

end PrimeFit

-- Public statement comparisons and dependency reports.
example : PrimeFit.dot_comm_stmt := PrimeFit.dot_comm
#print axioms PrimeFit.dot_comm
example : PrimeFit.energy_pos_stmt := PrimeFit.energy_pos
#print axioms PrimeFit.energy_pos
example : PrimeFit.single_energy_stmt := PrimeFit.single_energy
#print axioms PrimeFit.single_energy
example : PrimeFit.dot_bound_stmt := PrimeFit.dot_bound
#print axioms PrimeFit.dot_bound
example : PrimeFit.sum_bound_stmt := PrimeFit.sum_bound
#print axioms PrimeFit.sum_bound
example : PrimeFit.adjoint_stmt := PrimeFit.adjoint
#print axioms PrimeFit.adjoint
example : PrimeFit.mm_assoc_stmt := PrimeFit.mm_assoc
#print axioms PrimeFit.mm_assoc
example : PrimeFit.diag_swap_stmt := PrimeFit.diag_swap
#print axioms PrimeFit.diag_swap
example : PrimeFit.projector_entry_stmt := PrimeFit.projector_entry
#print axioms PrimeFit.projector_entry
example : PrimeFit.projection_control_stmt := PrimeFit.projection_control
#print axioms PrimeFit.projection_control
example : PrimeFit.projection_fit_stmt := PrimeFit.projection_fit
#print axioms PrimeFit.projection_fit
example : PrimeFit.row_optimal_stmt := PrimeFit.row_optimal
#print axioms PrimeFit.row_optimal
example : PrimeFit.preliminary_minimum_stmt := PrimeFit.preliminary_minimum
#print axioms PrimeFit.preliminary_minimum
example : PrimeFit.coords_stmt := PrimeFit.coords
#print axioms PrimeFit.coords
example : PrimeFit.zero_minimum_stmt := PrimeFit.zero_minimum
#print axioms PrimeFit.zero_minimum
example : PrimeFit.residual_gap_stmt := PrimeFit.residual_gap
#print axioms PrimeFit.residual_gap
example : PrimeFit.ridge_gap_stmt := PrimeFit.ridge_gap
#print axioms PrimeFit.ridge_gap
example : PrimeFit.ridge_minimum_stmt := PrimeFit.ridge_minimum
#print axioms PrimeFit.ridge_minimum
example : PrimeFit.dual_energy_stmt := PrimeFit.dual_energy
#print axioms PrimeFit.dual_energy
example : PrimeFit.dual_sum_stmt := PrimeFit.dual_sum
#print axioms PrimeFit.dual_sum
example : PrimeFit.scale_bound_stmt := PrimeFit.scale_bound
#print axioms PrimeFit.scale_bound
example : PrimeFit.joint_bound_stmt := PrimeFit.joint_bound
#print axioms PrimeFit.joint_bound
example : PrimeFit.bounded_dot_stmt := PrimeFit.bounded_dot
#print axioms PrimeFit.bounded_dot
example : PrimeFit.dual_cap_stmt := PrimeFit.dual_cap
#print axioms PrimeFit.dual_cap
example : PrimeFit.signal_scalar_stmt := PrimeFit.signal_scalar
#print axioms PrimeFit.signal_scalar
example : PrimeFit.signal_control_stmt := PrimeFit.signal_control
#print axioms PrimeFit.signal_control
example : PrimeFit.total_signal_stmt := PrimeFit.total_signal
#print axioms PrimeFit.total_signal
example : PrimeFit.mean_obstruction_stmt := PrimeFit.mean_obstruction
#print axioms PrimeFit.mean_obstruction
example : PrimeFit.bias_floor_stmt := PrimeFit.bias_floor
#print axioms PrimeFit.bias_floor
example : PrimeFit.flip_involutive_stmt := PrimeFit.flip_involutive
#print axioms PrimeFit.flip_involutive
example : PrimeFit.sign_flip_stmt := PrimeFit.sign_flip
#print axioms PrimeFit.sign_flip
example : PrimeFit.pair_score_stmt := PrimeFit.pair_score
#print axioms PrimeFit.pair_score
example : PrimeFit.clip_odd_stmt := PrimeFit.clip_odd
#print axioms PrimeFit.clip_odd
example : PrimeFit.signed_losses_stmt := PrimeFit.signed_losses
#print axioms PrimeFit.signed_losses
example : PrimeFit.scalar_pair_stmt := PrimeFit.scalar_pair
#print axioms PrimeFit.scalar_pair
example : PrimeFit.pair_obstruction_stmt := PrimeFit.pair_obstruction
#print axioms PrimeFit.pair_obstruction
example : PrimeFit.sum_uniform_stmt := PrimeFit.sum_uniform
#print axioms PrimeFit.sum_uniform
example : PrimeFit.fresh_row_stmt := PrimeFit.fresh_row
#print axioms PrimeFit.fresh_row
example : PrimeFit.average_bias_stmt := PrimeFit.average_bias
#print axioms PrimeFit.average_bias
example : PrimeFit.two_fit_floor_stmt := PrimeFit.two_fit_floor
#print axioms PrimeFit.two_fit_floor
example : PrimeFit.quarter_floor_stmt := PrimeFit.quarter_floor
#print axioms PrimeFit.quarter_floor
example : PrimeFit.corr_change_stmt := PrimeFit.corr_change
#print axioms PrimeFit.corr_change
example : PrimeFit.mv_change_stmt := PrimeFit.mv_change
#print axioms PrimeFit.mv_change
example : PrimeFit.equivariant_entry_stmt := PrimeFit.equivariant_entry
#print axioms PrimeFit.equivariant_entry
example : PrimeFit.input_bijection_stmt := PrimeFit.input_bijection
#print axioms PrimeFit.input_bijection
example : PrimeFit.exchange_stmt := PrimeFit.exchange
#print axioms PrimeFit.exchange
example : PrimeFit.leverage_sum_stmt := PrimeFit.leverage_sum
#print axioms PrimeFit.leverage_sum
example : PrimeFit.flip_row_info_stmt := PrimeFit.flip_row_info
#print axioms PrimeFit.flip_row_info
example : PrimeFit.prediction_past_stmt := PrimeFit.prediction_past
#print axioms PrimeFit.prediction_past
example : PrimeFit.bounded_at_stmt := PrimeFit.bounded_at
#print axioms PrimeFit.bounded_at
example : PrimeFit.path_repeat_stmt := PrimeFit.path_repeat
#print axioms PrimeFit.path_repeat
example : PrimeFit.path_pairs_stmt := PrimeFit.path_pairs
#print axioms PrimeFit.path_pairs
example : PrimeFit.average_gap_stmt := PrimeFit.average_gap
#print axioms PrimeFit.average_gap
example : PrimeFit.prefix_cost_stmt := PrimeFit.prefix_cost
#print axioms PrimeFit.prefix_cost
example : PrimeFit.samples_box_stmt := PrimeFit.samples_box
#print axioms PrimeFit.samples_box
example : PrimeFit.choose_cap_stmt := PrimeFit.choose_cap
#print axioms PrimeFit.choose_cap
example : PrimeFit.add_rounds_stmt := PrimeFit.add_rounds
#print axioms PrimeFit.add_rounds
example : PrimeFit.expected_sign_loss_stmt := PrimeFit.expected_sign_loss
#print axioms PrimeFit.expected_sign_loss
example : PrimeFit.clip_budget_stmt := PrimeFit.clip_budget
#print axioms PrimeFit.clip_budget
example : PrimeFit.clip_total_stmt := PrimeFit.clip_total
#print axioms PrimeFit.clip_total
example : PrimeFit.count_bad_stmt := PrimeFit.count_bad
#print axioms PrimeFit.count_bad
example : PrimeFit.sign_obstruction_stmt := PrimeFit.sign_obstruction
#print axioms PrimeFit.sign_obstruction
example : PrimeFit.gram_eval_stmt := PrimeFit.gram_eval
#print axioms PrimeFit.gram_eval
example : PrimeFit.energy_zero_stmt := PrimeFit.energy_zero
#print axioms PrimeFit.energy_zero
example : PrimeFit.gram_energy_stmt := PrimeFit.gram_energy
#print axioms PrimeFit.gram_energy
example : PrimeFit.range_zero_stmt := PrimeFit.range_zero
#print axioms PrimeFit.range_zero
example : PrimeFit.range_solve_stmt := PrimeFit.range_solve
#print axioms PrimeFit.range_solve
example : PrimeFit.column_range_stmt := PrimeFit.column_range
#print axioms PrimeFit.column_range
example : PrimeFit.transpose_mul_stmt := PrimeFit.transpose_mul
#print axioms PrimeFit.transpose_mul
example : PrimeFit.transpose_twice_stmt := PrimeFit.transpose_twice
#print axioms PrimeFit.transpose_twice
example : PrimeFit.symmetric_gram_stmt := PrimeFit.symmetric_gram
#print axioms PrimeFit.symmetric_gram
example : PrimeFit.lift_normal_stmt := PrimeFit.lift_normal
#print axioms PrimeFit.lift_normal
example : PrimeFit.first_exists_stmt := PrimeFit.first_exists
#print axioms PrimeFit.first_exists
example : PrimeFit.scaled_solve_stmt := PrimeFit.scaled_solve
#print axioms PrimeFit.scaled_solve
example : PrimeFit.fits_exist_stmt := PrimeFit.fits_exist
#print axioms PrimeFit.fits_exist
example : PrimeFit.policies_exist_stmt := PrimeFit.policies_exist
#print axioms PrimeFit.policies_exist
example : PrimeFit.basis_dot_stmt := PrimeFit.basis_dot
#print axioms PrimeFit.basis_dot
example : PrimeFit.residual_orthogonal_stmt := PrimeFit.residual_orthogonal
#print axioms PrimeFit.residual_orthogonal
example : PrimeFit.certificate_scalar_stmt := PrimeFit.certificate_scalar
#print axioms PrimeFit.certificate_scalar
example : PrimeFit.certificate_laws_stmt := PrimeFit.certificate_laws
#print axioms PrimeFit.certificate_laws
example : PrimeFit.certificate_test_stmt := PrimeFit.certificate_test
#print axioms PrimeFit.certificate_test
example : PrimeFit.null_lower_stmt := PrimeFit.null_lower
#print axioms PrimeFit.null_lower
example : PrimeFit.cutoff_valid_stmt := PrimeFit.cutoff_valid
#print axioms PrimeFit.cutoff_valid
example : PrimeFit.cutoff_solves_stmt := PrimeFit.cutoff_solves
#print axioms PrimeFit.cutoff_solves
example : PrimeFit.cutoff_residual_stmt := PrimeFit.cutoff_residual
#print axioms PrimeFit.cutoff_residual
example : PrimeFit.rank_optimum_stmt := PrimeFit.rank_optimum
#print axioms PrimeFit.rank_optimum

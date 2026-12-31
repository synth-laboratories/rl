import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
noncomputable section
namespace Structural
variable {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → S → ℝ)

def live : ℕ → (ℕ → S → A) → S → ℝ
  | 0, _, _ => 1
  | n+1, p, s => ∑ u, P s (p 0 s) u * live n (fun i => p (i+1)) u

omit [Fintype A] [Nonempty A] in
theorem rank_exists (hp : ∀ s a u, 0 ≤ P s a u) (H : ℕ)
    (bound : ∀ p s, live P H p s = 0) :
    ∃ r : S → ℕ, (∀ s, r s ≤ H) ∧ ∀ s a u, P s a u ≠ 0 → r u < r s := by
  classical
  have nn : ∀ n p s, 0 ≤ live P n p s := by
    intro n; induction n with
    | zero => intros; simp [live]
    | succ n ih => intros; rw [live]; exact Finset.sum_nonneg fun _ _ => mul_nonneg (hp _ _ _) (ih _ _)
  have ex (s : S) : ∃ n, ∀ p, live P n p s = 0 := ⟨H, fun p => bound p s⟩
  refine ⟨fun s => Nat.find (ex s), fun s => Nat.find_min' (ex s) (fun p => bound p s), ?_⟩
  intro s a u e
  change Nat.find (ex u) < Nat.find (ex s)
  have h : ∀ p, live P (Nat.find (ex s)) p s = 0 := Nat.find_spec (ex s)
  cases eq : Nat.find (ex s) with
  | zero => have z := h (fun _ _ => a); simp [eq, live] at z
  | succ n =>
    apply Nat.lt_succ_of_le
    apply Nat.find_min' (ex u)
    intro p
    let q : ℕ → S → A := fun i => Nat.casesOn (motive := fun _ => S → A) i (fun _ => a) p
    have z := h q
    rw [eq, live] at z
    change ∑ v, P s a v * live P n p v = 0 at z
    have le := Finset.single_le_sum (s := Finset.univ)
      (f := fun v => P s a v * live P n p v)
      (fun v _ => mul_nonneg (hp s a v) (nn n p v)) (Finset.mem_univ u)
    have zero : P s a u * live P n p u = 0 := le_antisymm (le.trans_eq z) (mul_nonneg (hp _ _ _) (nn _ _ _))
    exact (mul_eq_zero.mp zero).resolve_left e

abbrev Table (S A : Type) := S → A → ℝ
variable (d : ℕ → ℝ) (H : ℕ)
def V (x : Table S A) : ℕ → ℕ → S → ℝ
  | 0, _, _ => 0
  | n+1, k, s => Finset.univ.sup' Finset.univ_nonempty (fun a : A =>
      d k * x s a + ∑ u, P s a u * V x n (k+1) u)

def C (x : Table S A) (t : ℕ) (s : S) (a : A) := ∑ u, P s a u * V P d x H (t+1) u
def Q (x : Table S A) (t : ℕ) (s : S) (a : A) := x s a + C P d H x t s a

def inv (B : Table S A) : ℕ → Table S A
  | 0 => fun _ _ => 0
  | n+1 => fun s a => B s a - C P d H (inv B n) 0 s a

variable (r : S → ℕ) (edge : ∀ s a u, P s a u ≠ 0 → r u < r s)
include edge in
theorem localC (x y : Table S A) (s : S) (a : A)
    (h : ∀ u, r u < r s → ∀ b, x u b = y u b) : C P d H x 0 s a = C P d H y 0 s a := by
  have hv : ∀ n k u, r u < r s → V P d x n k u = V P d y n k u := by
    intro n; induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro k u hu
      rw [V, V]
      apply congrArg (Finset.univ.sup' Finset.univ_nonempty)
      funext b
      rw [h u hu b]
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      by_cases z : P u b v = 0
      · simp [z]
      · rw [ih _ _ ((edge u b v z).trans hu)]
  unfold C
  apply Finset.sum_congr rfl
  intro u _
  by_cases z : P s a u = 0
  · simp [z]
  · rw [hv _ _ _ (edge s a u z)]

theorem inversion (hp : ∀ s a u, 0 ≤ P s a u) (bound : ∀ p s, live P H p s = 0)
    (B x : Table S A) : Q P d H x 0 = B ↔ x = inv P d H B (H+1) := by
  obtain ⟨ρ, cap, dec⟩ := rank_exists P hp H bound
  let f := inv P d H B
  have stab : ∀ n m s, ρ s < n → n ≤ m → ∀ a, f n s a = f m s a := by
    intro n; induction n with
    | zero => intros; omega
    | succ n ih =>
      intro m s hs hm a
      cases m with
      | zero => omega
      | succ m =>
        change inv P d H B (n+1) s a = inv P d H B (m+1) s a
        rw [inv, inv]
        exact congrArg (B s a - ·) (localC P d H ρ dec _ _ s a fun u hu => ih m u (by omega) (by omega))
  constructor
  · intro eq
    have agree : ∀ n s, ρ s < n → ∀ a, x s a = f n s a := by
      intro n; induction n with
      | zero => intros; omega
      | succ n ih =>
        intro s hs a
        have e := congrFun (congrFun eq s) a
        unfold Q at e
        rw [localC P d H ρ dec x (f n) s a (fun u hu => ih u (by omega))] at e
        change x s a = inv P d H B (n+1) s a
        rw [inv]
        exact eq_sub_of_add_eq e
    funext s a
    exact agree _ s (Nat.lt_succ_of_le (cap s)) a
  · rintro rfl
    funext s a
    have e := stab (H+1) (H+2) s (Nat.lt_succ_of_le (cap s)) (by omega) a
    have step (n : ℕ) : f (n+1) s a = B s a - C P d H (f n) 0 s a := by
      unfold f; rw [inv]
    exact eq_sub_iff_add_eq.mp (e.trans (step (H+1)))

theorem realize (hp : ∀ s a u, 0 ≤ P s a u) (bound : ∀ p s, live P H p s = 0)
    (T : ℕ → Table S A) : (∃ x, ∀ t, Q P d H x t = T t) ↔
    ∀ t, Q P d H (inv P d H (T 0) (H+1)) t = T t := by
  constructor
  · rintro ⟨x,h⟩
    rw [← (inversion P d H hp bound _ x).mp (h 0)]
    exact h
  · exact fun h => ⟨_,h⟩

def mean (R : S → A → Option S → ℝ) : Table S A := fun s a =>
  (1 - ∑ u, P s a u) * R s a none + ∑ u, P s a u * R s a (some u)

theorem transition_iff (hp : ∀ s a u, 0 ≤ P s a u) (bound : ∀ p s, live P H p s = 0)
    (R : S → A → Option S → ℝ) (Φ : S → ℕ → ℝ) :
    let T := fun t s a => Q P d H (mean P R) t s a + Φ s t
    (∃ R', ∀ t, Q P d H (mean P R') t = T t) ↔
    ∀ t, Q P d H (inv P d H (T 0) (H+1)) t = T t := by
  intro T
  rw [← realize P d H hp bound T]
  constructor
  · rintro ⟨R',h⟩; exact ⟨_,h⟩
  · rintro ⟨x,h⟩
    refine ⟨fun s a _ => x s a, ?_⟩
    have hm : mean P (fun s a _ => x s a) = x := by
      funext s a
      unfold mean
      simp only [← Finset.sum_mul]
      ring
    rw [hm]; exact h
end Structural

end
noncomputable section
namespace Structural
variable {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → S → ℝ) (d : ℕ → ℝ) (H : ℕ)

def drift (x y : Table S A) (t : ℕ) (u : S) :=
  (V P d y H (t+1) u - V P d x H (t+1) u) -
  (V P d y H 1 u - V P d x H 1 u)

theorem local_iff (hp : ∀ s a u, 0 ≤ P s a u) (bound : ∀ p s, live P H p s = 0)
    (R : S → A → Option S → ℝ) (Φ : S → ℕ → ℝ) :
    let x := mean P R
    let y := inv P d H (fun s a => Q P d H x 0 s a + Φ s 0) (H+1)
    (∃ R', ∀ t s a, Q P d H (mean P R') t s a = Q P d H x t s a + Φ s t) ↔
    ∀ t s a, Φ s t - Φ s 0 = ∑ u, P s a u * drift P d H x y t u := by
  intro x y
  let T := fun t s a => Q P d H x t s a + Φ s t
  have init : Q P d H y 0 = T 0 := (inversion P d H hp bound (T 0) y).mpr rfl
  have first : (∃ R', ∀ t s a, Q P d H (mean P R') t s a = Q P d H x t s a + Φ s t) ↔
      ∀ t, Q P d H y t = T t := by
    refine Iff.trans ?_ (transition_iff P d H hp bound R Φ)
    constructor
    · rintro ⟨R',h⟩; exact ⟨R',fun t => funext fun s => funext fun a => h t s a⟩
    · rintro ⟨R',h⟩; exact ⟨R',fun t s a => congrFun (congrFun (h t) s) a⟩
  rw [first]
  apply forall_congr'
  intro t
  rw [funext_iff]
  apply forall_congr'
  intro s
  rw [funext_iff]
  apply forall_congr'
  intro a
  have e := congrFun (congrFun init s) a
  dsimp only [T, Q, C, drift, Nat.zero_add] at e ⊢
  simp only [mul_sub, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith
end Structural

end
noncomputable section
namespace Structural
variable {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → S → ℝ) (d : ℕ → ℝ)

abbrev Policy (S A : Type) := List (S × A) → S → A → ℝ

def admissible (π : Policy S A) : Prop :=
  ∀ h s, (∀ a, 0 ≤ π h s a) ∧ ∑ a, π h s a = 1

def subkernel : Prop :=
  (∀ s a u, 0 ≤ P s a u) ∧ ∀ s a, ∑ u, P s a u ≤ 1

def policyReturn (x : Table S A) (π : Policy S A) : ℕ → ℕ → List (S × A) → S → ℝ
  | 0, _, _, _ => 0
  | n+1, k, h, s => ∑ a, π h s a * (d k * x s a + ∑ u, P s a u * policyReturn x π n (k+1) ((s, a) :: h) u)

theorem policy_le_V (hp : ∀ s a u, 0 ≤ P s a u) (x : Table S A)
    (π : Policy S A) (hπ : admissible π) :
    ∀ n k h s, policyReturn P d x π n k h s ≤ V P d x n k s := by
  classical
  intro n
  induction n with
  | zero => intros; simp [policyReturn, V]
  | succ n ih =>
    intro k h s
    rw [policyReturn, V]
    let f := fun a : A => d k * x s a + ∑ u, P s a u * V P d x n (k+1) u
    calc
      _ ≤ ∑ a, π h s a * f a := by
        apply Finset.sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left _ ((hπ h s).1 a)
        exact add_le_add le_rfl (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (ih _ _ _) (hp _ _ _))
      _ ≤ ∑ a, π h s a * Finset.univ.sup' Finset.univ_nonempty f := by
        exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (Finset.le_sup' f (Finset.mem_univ a)) ((hπ h s).1 a)
      _ = _ := by rw [← Finset.sum_mul, (hπ h s).2, one_mul]

theorem attain (x : Table S A) (H K : ℕ) :
    ∃ π : Policy S A, admissible π ∧ ∀ s, policyReturn P d x π H K [] s = V P d x H K s := by
  classical
  let f := fun (n k : ℕ) (s : S) (a : A) => d k * x s a + ∑ u, P s a u * V P d x n (k+1) u
  have ex (n k : ℕ) (s : S) : ∃ a, V P d x (n+1) k s = f n k s a := by
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (f n k s)
    rw [V]; exact ⟨a, ha⟩
  choose b hb using ex
  let π : Policy S A := fun h s a => if a = b (H-h.length-1) (K+h.length) s then 1 else 0
  refine ⟨π, ?_, ?_⟩
  · intro h s
    constructor
    · intro a; unfold π; split <;> norm_num
    · simp [π]
  have go : ∀ n (h : List (S × A)), n + h.length = H → ∀ s,
      policyReturn P d x π n (K+h.length) h s = V P d x n (K+h.length) s := by
    intro n; induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro h e s
      have step (a : A) (u : S) : policyReturn P d x π n (K+h.length+1) ((s,a)::h) u = V P d x n (K+h.length+1) u := by
        simpa only [List.length_cons, Nat.add_assoc] using ih ((s,a)::h) (by rw [List.length_cons]; omega) u
      rw [policyReturn, hb n (K+h.length) s]
      simp only [step]
      have en : H-h.length-1 = n := by omega
      simp [π, en, f]
  exact go H [] (by simp)

def bestReturn (x : Table S A) (n k : ℕ) (s : S) :=
  sSup {v : ℝ | ∃ π : Policy S A, admissible π ∧ policyReturn P d x π n k [] s = v}

theorem best_eq (hp : subkernel P) (x : Table S A) (n k : ℕ) (s : S) :
    bestReturn P d x n k s = V P d x n k s := by
  obtain ⟨π, hπ, e⟩ := attain P d x n k
  apply IsGreatest.csSup_eq
  refine ⟨⟨π,hπ,e s⟩, ?_⟩
  rintro v ⟨q,hq,rfl⟩
  exact policy_le_V P d hp.1 x q hq n k [] s

def policyQ (H : ℕ) (x : Table S A) (t : ℕ) (s : S) (a : A) :=
  x s a + ∑ u, P s a u * bestReturn P d x H (t+1) u

theorem policy_iff (H : ℕ) (hp : subkernel P) (bound : ∀ p s, live P H p s = 0)
    (R : S → A → Option S → ℝ) (Φ : S → ℕ → ℝ) :
    let T := fun t s a => policyQ P d H (mean P R) t s a + Φ s t
    (∃ R', ∀ t, policyQ P d H (mean P R') t = T t) ↔
    ∀ t, policyQ P d H (inv P d H (T 0) (H+1)) t = T t := by
  have eq : policyQ P d H = Q P d H := by
    funext x t s a; simp only [policyQ, best_eq P d hp, Q, C]
  rw [eq]
  exact transition_iff P d H hp.1 bound R Φ
end Structural

end

noncomputable section
namespace Examples
open Structural

def P (s a u : Bool) : ℝ := if s = false ∧ a = true ∧ u = true then 1 else 0
def d (k : ℕ) : ℝ := if k ≤ 1 then 1 else 0
def extend : Table Bool Bool := fun s _ => if s = false then 2 else 0
def obstruct : Table Bool Bool := fun s a => if s = false ∧ a = true then 0 else 1

lemma V_extend (n k : ℕ) : V P d extend n k true = 0 := by
  cases n <;> simp [V, P, extend]

lemma V_obstruct (n k : ℕ) : V P d obstruct (n+1) k true = d k := by
  simp [V, P, obstruct]

theorem extending (t : ℕ) (s a : Bool) :
    Q P d 2 extend t s a = if s = false then 2 else 0 := by
  cases s <;> cases a <;> simp [Q, C, P, extend, V_extend]

theorem nonextending_zero (s a : Bool) : Q P d 2 obstruct 0 s a = 1 := by
  cases s <;> cases a <;> simp [Q, C, P, obstruct, V_obstruct, d]

theorem nonextending_later : Q P d 2 obstruct 1 false false = 1 ∧
    Q P d 2 obstruct 1 false true = 0 := by
  simp [Q, C, P, obstruct, V_obstruct, d]

theorem impossible : ¬ ∃ x : Table Bool Bool, (∀ s a, Q P d 2 x 0 s a = 1) ∧
    Q P d 2 x 1 false false = Q P d 2 x 1 false true := by
  rintro ⟨x,h,e⟩
  have hp : ∀ s a u, 0 ≤ P s a u := by intros; unfold P; split <;> norm_num
  have bd : ∀ p s, live P 2 p s = 0 := by
    intro p s; simp [live, P]
  have eq : x = obstruct := by
    apply (inversion P d 2 hp bd (fun _ _ => 1) x).mp (funext fun s => funext fun a => h s a) |>.trans
    exact ((inversion P d 2 hp bd (fun _ _ => 1) obstruct).mp (funext fun s => funext fun a => nonextending_zero s a)).symm
  rw [eq, nonextending_later.1, nonextending_later.2] at e
  norm_num at e
end Examples

end
noncomputable section
namespace Structural
variable {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → S → ℝ) (d : ℕ → ℝ) (H : ℕ)

theorem row_shift (r : S → ℕ) (edge : ∀ s a u, P s a u ≠ 0 → r u < r s)
    (x y : Table S A) (s : S) (c : ℝ)
    (low : ∀ u, r u < r s → ∀ a, y u a = x u a)
    (row : ∀ a, y s a = x s a + c) (n k : ℕ) :
    V P d y (n+1) k s = V P d x (n+1) k s + d k * c := by
  have hv : ∀ m i u, r u < r s → V P d y m i u = V P d x m i u := by
    intro m; induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro i u hu
      rw [V, V]
      apply congrArg (Finset.univ.sup' Finset.univ_nonempty)
      funext a
      rw [low u hu a]
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      by_cases z : P u a v = 0
      · simp [z]
      · rw [ih _ _ ((edge u a v z).trans hu)]
  let f := fun (w : Table S A) (a : A) => d k * w s a + ∑ u, P s a u * V P d w n (k+1) u
  have hf (a : A) : f y a = f x a + d k * c := by
    have e : (∑ u, P s a u * V P d y n (k+1) u) = ∑ u, P s a u * V P d x n (k+1) u := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases z : P s a u = 0
      · simp [z]
      · rw [hv _ _ _ (edge s a u z)]
    unfold f; rw [e, row]; ring
  rw [V, V]
  obtain ⟨a, ha, ea⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (f y)
  obtain ⟨b, hb, eb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (f x)
  change Finset.univ.sup' Finset.univ_nonempty (f y) = Finset.univ.sup' Finset.univ_nonempty (f x) + d k * c
  apply le_antisymm
  · rw [ea, hf]; exact add_le_add (Finset.le_sup' (f x) ha) le_rfl
  · rw [eb, ← hf]; exact Finset.le_sup' (f y) hb

theorem drift_onto (hp : ∀ s a u, 0 ≤ P s a u) (bound : ∀ p s, live P H p s = 0)
    (x : Table S A) (t : ℕ) (ht : d (t+1) ≠ d 1) (g : S → ℝ) :
    ∃ (φ : S → ℝ) (y : Table S A), Q P d H y 0 = (fun s a => Q P d H x 0 s a + φ s) ∧
      ∀ u, (V P d y H (t+1) u - V P d x H (t+1) u) - (V P d y H 1 u - V P d x H 1 u) = g u := by
  classical
  obtain ⟨r, cap, edge⟩ := rank_exists P hp H bound
  let D := fun (y : Table S A) u => (V P d y H (t+1) u - V P d x H (t+1) u) - (V P d y H 1 u - V P d x H 1 u)
  let Y := fun (φ : S → ℝ) => inv P d H (fun s a => Q P d H x 0 s a + φ s) (H+1)
  have init (φ : S → ℝ) : Q P d H (Y φ) 0 = fun s a => Q P d H x 0 s a + φ s :=
    (inversion P d H hp bound _ _).mpr rfl
  have step : ∀ n, ∃ φ, ∀ u, r u < n → D (Y φ) u = g u := by
    intro n; induction n with
    | zero => exact ⟨fun _ => 0, fun u h => by omega⟩
    | succ n ih =>
      obtain ⟨φ, good⟩ := ih
      let c := fun u => if r u = n then (g u - D (Y φ) u) / (d (t+1) - d 1) else 0
      let ψ := fun u => φ u + c u
      have eq (u : S) (low : ∀ v, r v < r u → ∀ a, Y ψ v a = Y φ v a) (a : A) :
          Y ψ u a = Y φ u a + c u := by
        have e := congrFun (congrFun (init ψ) u) a
        have f := congrFun (congrFun (init φ) u) a
        dsimp only [Q] at e f
        rw [localC P d H r edge _ _ u a low] at e
        change _ = Q P d H x 0 u a + (φ u + c u) at e
        unfold Q at e
        linarith
      have same : ∀ m u, r u < m → r u < n → ∀ a, Y ψ u a = Y φ u a := by
        intro m; induction m with
        | zero => intros; omega
        | succ m ih =>
          intro u hu hn a
          rw [eq u (fun v hv => ih v (by omega) (by omega)) a]
          simp [c, hn.ne]
      refine ⟨ψ, ?_⟩
      intro u hu
      have low := fun v (hv : r v < r u) => same n v (by omega) (by omega)
      have shift (k : ℕ) : V P d (Y ψ) H k u = V P d (Y φ) H k u + d k * c u := by
        cases h : H with
        | zero =>
          have z := bound (fun _ _ => Classical.arbitrary A) u
          simp [h, live] at z
        | succ m => exact row_shift P d r edge _ _ u _ low (eq u low) m k
      have diff : D (Y ψ) u = D (Y φ) u + (d (t+1) - d 1) * c u := by
        unfold D; rw [shift, shift 1]; ring
      rw [diff]
      by_cases h : r u = n
      · simp only [c, h, ite_true, mul_div_cancel₀ _ (sub_ne_zero.mpr ht)]; ring
      · simp [c, h, good u (by omega)]
  obtain ⟨φ, h⟩ := step (H+1)
  exact ⟨φ, Y φ, init φ, fun u => h u (Nat.lt_succ_of_le (cap u))⟩
end Structural
-- Append after FRL149All and FRL149Onto.
namespace Structural
variable {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → S → ℝ) (d : ℕ → ℝ) (H : ℕ)

def EverySlice (R : S → A → Option S → ℝ) : Prop :=
  ∀ φ : S → ℝ, ∃ (Φ : S → ℕ → ℝ) (R' : S → A → Option S → ℝ),
    (∀ s, Φ s 0 = φ s) ∧ ∀ t s a,
      Q P d H (mean P R') t s a = Q P d H (mean P R) t s a + Φ s t

theorem classification (hp : ∀ s a u, 0 ≤ P s a u) (bound : ∀ p s, live P H p s = 0)
    (R : S → A → Option S → ℝ) : EverySlice P d H R ↔
    (∀ t : ℕ, d (t+1) = d 1) ∨ (∀ s a b u, P s a u = P s b u) := by
  classical
  let x := mean P R
  constructor
  · intro all
    by_cases h : ∀ t : ℕ, d (t+1) = d 1
    · exact Or.inl h
    push Not at h
    obtain ⟨t, ht⟩ := h
    right
    intro s a b u
    let g := fun v : S => if v = u then (1 : ℝ) else 0
    obtain ⟨φ, y, init, onto⟩ := drift_onto P d H hp bound x t ht g
    obtain ⟨Φ, R', h0, score⟩ := all φ
    have test := (local_iff P d H hp bound R Φ).mp ⟨R', score⟩
    have ey : y = inv P d H (fun v i => Q P d H x 0 v i + Φ v 0) (H+1) := by
      apply (inversion P d H hp bound _ _).mp
      simpa only [h0] using init
    have eg : drift P d H x y t = g := funext onto
    have row (i : A) : Φ s t - Φ s 0 = P s i u := by
      have e := test t s i
      change Φ s t - Φ s 0 = ∑ v, P s i v * drift P d H x (inv P d H (fun w j => Q P d H x 0 w j + Φ w 0) (H+1)) t v at e
      rw [← ey, eg] at e
      simpa [g] using e
    exact (row a).symm.trans (row b)
  · intro casesD φ
    let y := inv P d H (fun s a => Q P d H x 0 s a + φ s) (H+1)
    let a₀ := Classical.arbitrary A
    let F := fun s t a => ∑ u, P s a u * drift P d H x y t u
    have rows (s : S) (t : ℕ) (a : A) : F s t a₀ = F s t a := by
      rcases casesD with flat | same
      · have hv (w : Table S A) : ∀ n i j, V P d w n (i+1) = V P d w n (j+1) := by
          intro n; induction n with
          | zero => intros; rfl
          | succ n ih =>
            intro i j; funext u
            rw [V, V, flat i, flat j, ih (i+1) (j+1)]
        have z (u : S) : drift P d H x y t u = 0 := by
          unfold drift
          rw [hv y H t 0, hv x H t 0]; simp
        simp [F, z]
      · unfold F
        exact Finset.sum_congr rfl fun u _ => congrArg (· * drift P d H x y t u) (same s a₀ a u)
    let Φ := fun s t => φ s + F s t a₀
    have h0 (s : S) : Φ s 0 = φ s := by simp [Φ, F, drift]
    suffices ∃ R', ∀ t s a, Q P d H (mean P R') t s a = Q P d H x t s a + Φ s t by
      obtain ⟨R', h⟩ := this
      exact ⟨Φ, R', h0, h⟩
    apply (local_iff P d H hp bound R Φ).mpr
    intro t s a
    simp only [h0]
    change φ s + F s t a₀ - φ s = F s t a
    rw [rows s t a]; ring
end Structural

end
open Structural

example : ∀ {S A : Type} [Fintype S] (P : S → A → S → ℝ) (_hp : ∀ s a u, 0 ≤ P s a u) (H : ℕ) (_bound : ∀ p s, live P H p s = 0), ∃ r : S → ℕ, (∀ s, r s ≤ H) ∧ ∀ s a u, P s a u ≠ 0 → r u < r s := Structural.rank_exists
#print axioms Structural.rank_exists

example : ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → S → ℝ) (d : ℕ → ℝ) (H : ℕ) (_hp : ∀ s a u, 0 ≤ P s a u) (_bound : ∀ p s, live P H p s = 0) (B x : Table S A), Q P d H x 0 = B ↔ x = inv P d H B (H+1) := Structural.inversion
#print axioms Structural.inversion

example : ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → S → ℝ) (d : ℕ → ℝ) (H : ℕ) (_hp : ∀ s a u, 0 ≤ P s a u) (_bound : ∀ p s, live P H p s = 0) (T : ℕ → Table S A), (∃ x, ∀ t, Q P d H x t = T t) ↔ ∀ t, Q P d H (inv P d H (T 0) (H+1)) t = T t := Structural.realize
#print axioms Structural.realize

example : ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → S → ℝ) (d : ℕ → ℝ) (H : ℕ) (_hp : ∀ s a u, 0 ≤ P s a u) (_bound : ∀ p s, live P H p s = 0) (R : S → A → Option S → ℝ) (Φ : S → ℕ → ℝ), let T := fun t s a => Q P d H (mean P R) t s a + Φ s t; (∃ R', ∀ t, Q P d H (mean P R') t = T t) ↔ ∀ t, Q P d H (inv P d H (T 0) (H+1)) t = T t := Structural.transition_iff
#print axioms Structural.transition_iff

example : ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → S → ℝ) (d : ℕ → ℝ) (H : ℕ) (_hp : ∀ s a u, 0 ≤ P s a u) (_bound : ∀ p s, live P H p s = 0) (R : S → A → Option S → ℝ) (Φ : S → ℕ → ℝ), let x := mean P R; let y := inv P d H (fun s a => Q P d H x 0 s a + Φ s 0) (H+1); (∃ R', ∀ t s a, Q P d H (mean P R') t s a = Q P d H x t s a + Φ s t) ↔ ∀ t s a, Φ s t - Φ s 0 = ∑ u, P s a u * drift P d H x y t u := Structural.local_iff
#print axioms Structural.local_iff

example : ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → S → ℝ) (d : ℕ → ℝ) (H : ℕ) (_hp : subkernel P) (_bound : ∀ p s, live P H p s = 0) (R : S → A → Option S → ℝ) (Φ : S → ℕ → ℝ), let T := fun t s a => policyQ P d H (mean P R) t s a + Φ s t; (∃ R', ∀ t, policyQ P d H (mean P R') t = T t) ↔ ∀ t, policyQ P d H (inv P d H (T 0) (H+1)) t = T t := Structural.policy_iff
#print axioms Structural.policy_iff
open Examples

example : ∀ (t : ℕ) (s a : Bool), Q P d 2 extend t s a = if s = false then 2 else 0 := Examples.extending
#print axioms Examples.extending

example : ¬ ∃ x : Table Bool Bool, (∀ s a, Q P d 2 x 0 s a = 1) ∧ Q P d 2 x 1 false false = Q P d 2 x 1 false true := Examples.impossible
#print axioms Examples.impossible

example : ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → S → ℝ) (d : ℕ → ℝ) (H : ℕ) (_hp : ∀ s a u, 0 ≤ P s a u) (_bound : ∀ p s, live P H p s = 0) (x : Table S A) (t : ℕ) (_ht : d (t+1) ≠ d 1) (g : S → ℝ), ∃ (φ : S → ℝ) (y : Table S A), Q P d H y 0 = (fun s a => Q P d H x 0 s a + φ s) ∧ ∀ u, (V P d y H (t+1) u - V P d x H (t+1) u) - (V P d y H 1 u - V P d x H 1 u) = g u := Structural.drift_onto
#print axioms Structural.drift_onto

example : ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (P : S → A → S → ℝ) (d : ℕ → ℝ) (H : ℕ) (_hp : ∀ s a u, 0 ≤ P s a u) (_bound : ∀ p s, live P H p s = 0) (R : S → A → Option S → ℝ), EverySlice P d H R ↔ (∀ t : ℕ, d (t+1) = d 1) ∨ (∀ s a b u, P s a u = P s b u) := Structural.classification
#print axioms Structural.classification

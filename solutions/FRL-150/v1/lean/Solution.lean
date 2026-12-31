import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
open scoped Classical
open scoped BigOperators
noncomputable section
namespace FRL150
variable {S A : Type} [Fintype S] [Fintype A]

structure MDP (S A : Type) [Fintype S] where
  r : S → A → ℝ
  P : S → A → S → ℝ
  r_mem : ∀ s a, 0 ≤ r s a ∧ r s a ≤ 1
  P_nonneg : ∀ s a t, 0 ≤ P s a t
  P_sum : ∀ s a, ∑ t, P s a t = 1

def Coupling (p q : S → ℝ) (w : S → S → ℝ) : Prop :=
  (∀ x y, 0 ≤ w x y) ∧ (∀ x, ∑ y, w x y = p x) ∧ (∀ y, ∑ x, w x y = q y)
def cost (d w : S → S → ℝ) : ℝ := ∑ x, ∑ y, w x y * d x y
def W1 (d : S → S → ℝ) (p q : S → ℝ) : ℝ := sInf {c | ∃ w, Coupling p q w ∧ c = cost d w}

def metric (M : MDP S A) (g : ℝ) (π : S → A) : ℕ → S → S → ℝ
  | 0 => fun _ _ => 0
  | n+1 => fun s t => |M.r s (π s) - M.r t (π t)| + g * W1 (metric M g π n) (M.P s (π s)) (M.P t (π t))

/-- first maximiser in a fixed order -/
def pick {α : Type} (f : α → ℝ) : List α → Option α
  | [] => none
  | a :: l => match pick f l with
    | none => some a
    | some b => if f b ≤ f a then some a else some b

def nbrs (d : S → S → ℝ) (e : ℝ) (s : S) : ℝ := ((Finset.univ.filter fun t => d s t ≤ e).card : ℝ)

def blocks (d : S → S → ℝ) (e : ℝ) : ℕ → List S → List (List S)
  | 0, _ => []
  | k+1, U => match pick (nbrs d e) U with
    | none => []
    | some c => U.filter (fun t => t = c ∨ d c t ≤ e) ::
        blocks d e k (U.filter fun t => ¬ (t = c ∨ d c t ≤ e))

def avg (G : List S) (f : S → ℝ) : ℝ := (G.map f).sum / G.length
def Solves (M : MDP S A) (g : ℝ) (π : S → A) (B : List (List S)) (v : List S → ℝ) : Prop :=
  ∀ G ∈ B, v G = avg G (fun s => M.r s (π s)) +
    g * (B.map fun H => avg G (fun s => (H.map (M.P s (π s))).sum) * v H).sum
def lift (B : List (List S)) (v : List S → ℝ) (s : S) : ℝ := ((B.filter fun G => s ∈ G).map v).sum
def Q (M : MDP S A) (g : ℝ) (V : S → ℝ) (s : S) (a : A) : ℝ := M.r s a + g * ∑ t, M.P s a t * V t

/-- One round, given the distance table `d` of the current policy. The reduced system is
solvable and EVERY solution gives the same greedy policy. -/
def StepWith (d : S → S → ℝ) (M : MDP S A) (g e : ℝ) (so : List S) (ao : List A)
    (π π' : S → A) : Prop :=
  let B := blocks d e (Fintype.card S) so
  (∃ v, Solves M g π B v) ∧
  ∀ v, Solves M g π B v → ∀ s, pick (Q M g (lift B v) s) ao = some (π' s)

/-- One round with the metric rebuilt from zero for `n` steps. -/
def Step (M : MDP S A) (g e : ℝ) (n : ℕ) (so : List S) (ao : List A) (π π' : S → A) : Prop :=
  StepWith (metric M g π n) M g e so ao π π'

/-- Exact fixed point of the policy bisimulation operator. -/
def IsBisim (M : MDP S A) (g : ℝ) (π : S → A) (d : S → S → ℝ) : Prop :=
  ∀ s t, d s t = |M.r s (π s) - M.r t (π t)| + g * W1 d (M.P s (π s)) (M.P t (π t))

def IsPseudometric (d : S → S → ℝ) : Prop :=
  (∀ s, d s s = 0) ∧ (∀ s t, 0 ≤ d s t) ∧ (∀ s t, d s t = d t s) ∧ ∀ s t u, d s u ≤ d s t + d t u

def dirac (b : S) : S → ℝ := fun t => if t = b then 1 else 0

theorem dirac_dot (b : S) (f : S → ℝ) : ∑ t, dirac b t * f t = f b := by
  rw [Finset.sum_eq_single b (fun t _ h => by simp [dirac, h]) (by simp)]; simp [dirac]

theorem dirac_sum (b : S) : ∑ t, dirac b t = 1 := by simpa using dirac_dot b (fun _ => 1)

theorem W1_dirac (d : S → S → ℝ) (a b : S) : W1 d (dirac a) (dirac b) = d a b := by
  have : {c | ∃ w, Coupling (dirac a) (dirac b) w ∧ c = cost d w} = {d a b} := by
    ext c; constructor
    · rintro ⟨w, ⟨h0, h1, h2⟩, rfl⟩
      have za : ∀ x y, x ≠ a → w x y = 0 := by
        intro x y hx
        have h : ∑ y, w x y = 0 := by rw [h1 x]; simp [dirac, hx]
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => h0 x y)).1 h y (Finset.mem_univ y)
      have zb : ∀ x y, y ≠ b → w x y = 0 := by
        intro x y hy
        have h : ∑ x, w x y = 0 := by rw [h2 y]; simp [dirac, hy]
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => h0 x y)).1 h x (Finset.mem_univ x)
      have one : w a b = 1 := by
        have h := h1 a
        rw [Finset.sum_eq_single b (fun y _ hy => zb a y hy) (by simp)] at h
        simpa [dirac] using h
      rw [Set.mem_singleton_iff, cost,
        Finset.sum_eq_single a (fun x _ hx => Finset.sum_eq_zero fun y _ => by rw [za x y hx, zero_mul])
          (by simp),
        Finset.sum_eq_single b (fun y _ hy => by rw [zb a y hy, zero_mul]) (by simp), one, one_mul]
    · rintro rfl
      refine ⟨fun x y => dirac a x * dirac b y, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro x y; simp only [dirac]; split_ifs <;> norm_num
      · intro x; rw [← Finset.mul_sum, dirac_sum, mul_one]
      · intro y; rw [← Finset.sum_mul, dirac_sum, one_mul]
      · simp only [cost, mul_assoc, ← Finset.mul_sum, dirac_dot]
  rw [W1, this, csInf_singleton]

/-! ### The two-state family: false = X, true = Y; action false goes to Y, action true stays -/

def M (c : ℝ) (h : 0 ≤ c ∧ c ≤ 1) : MDP Bool Bool where
  r s a := if s then 0 else if a then c else 1
  P s a := dirac (s || !a)
  r_mem := by intro s a; cases s <;> cases a <;> simp [h.1, h.2]
  P_nonneg := by intro s a t; unfold dirac; split <;> norm_num
  P_sum := by intro s a; cases s <;> cases a <;> simp [dirac]

def go : Bool → Bool := fun _ => false
def stay : Bool → Bool := fun s => !s

theorem M_r (c h s a) : (M c h).r s a = if s then 0 else if a then c else 1 := rfl
theorem M_P (c h s a) : (M c h).P s a = dirac (s || !a) := rfl

theorem metric_diag_two (c h) (p : Bool → Bool) (n : ℕ) (s : Bool) : metric (M c h) (1/2) p n s s = 0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [metric, M_P, W1_dirac, ih]; simp

theorem metric_go (c h) (n : ℕ) (s t : Bool) :
    metric (M c h) (1/2) go (n+1) s t = if s = t then 0 else 1 := by
  simp only [metric, M_P, W1_dirac]
  cases s <;> cases t <;> simp only [go, M_r, Bool.not_false, Bool.or_true, metric_diag_two] <;> simp

theorem metric_stay (c h) (n : ℕ) (s t : Bool) :
    metric (M c h) (1/2) stay n s t = if s = t then 0 else 2*c*(1-(1/2)^n) := by
  induction n generalizing s t with
  | zero => simp [metric]
  | succ n ih =>
    have hc := abs_of_nonneg h.1
    simp only [metric, M_P, W1_dirac, ih, M_r]
    cases s <;> cases t <;> simp [stay, hc, pow_succ] <;> ring

theorem blocks_split_two (d : Bool → Bool → ℝ) (e : ℝ) (h00 : d false false ≤ e) (h11 : d true true ≤ e)
    (h01 : ¬ d false true ≤ e) (h10 : ¬ d true false ≤ e) :
    blocks d e 2 [false,true] = [[false],[true]] := by
  have n0 : nbrs d e false = 1 := by simp [nbrs, Finset.filter_insert, Finset.filter_singleton, h00, h01]
  have n1 : nbrs d e true = 1 := by simp [nbrs, Finset.filter_insert, Finset.filter_singleton, h11, h10]
  have p : pick (nbrs d e) [false,true] = some false := by simp [pick, n0, n1]
  rw [blocks, p]; simp [List.filter, h01, blocks, pick]

theorem blocks_merge_two (d : Bool → Bool → ℝ) (e : ℝ) (h : ∀ s t, d s t ≤ e) :
    blocks d e 2 [false,true] = [[false,true]] := by
  have p : pick (nbrs d e) [false,true] = some false := by simp [pick, nbrs, h]
  rw [blocks, p]; simp [List.filter, h, blocks, pick]

/-- For EVERY number n ≥ 1 of metric steps there is a two-state model with a strict two-cycle. -/
def Target : Prop := ∀ n : ℕ, 1 ≤ n →
    ∃ (m : MDP Bool Bool) (g e : ℝ) (p : ℕ → Bool → Bool), 0 < g ∧ g < 1 ∧ 0 < e ∧
      (∀ k, Step m g e n [false,true] [false,true] (p k) (p (k+1))) ∧
      (∀ k, p (k+2) = p k) ∧ p 1 ≠ p 0

theorem cycle_all_n : Target := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  set x : ℝ := (1/2)^(m+1) with hx
  have x0 : 0 < x := by positivity
  have x1 : x ≤ 1/2 := by
    rw [hx, pow_succ]; have : ((1:ℝ)/2)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hc : 0 ≤ 1/2 + x/4 ∧ 1/2 + x/4 ≤ 1 := by constructor <;> linarith
  let c := 1/2 + x/4
  let e := 1 - x/2
  have e1 : ¬ (1:ℝ) ≤ e := by simp only [e]; linarith
  have e0 : 0 ≤ e := by simp only [e]; linarith
  have e2 : 2*c*(1-x) ≤ e := by simp only [e, c]; nlinarith
  have Bgo : blocks (metric (M c hc) (1/2) go (m+1)) e 2 [false,true] = [[false],[true]] := by
    apply blocks_split_two <;> rw [metric_go] <;> simp [e0, e1]
  have Bst : blocks (metric (M c hc) (1/2) stay (m+1)) e 2 [false,true] = [[false,true]] := by
    apply blocks_merge_two; intro s t; rw [metric_stay, ← hx]; split <;> assumption
  refine ⟨M c hc, 1/2, e, fun k => if k % 2 = 0 then go else stay, by norm_num, by norm_num, by simp only [e]; linarith, ?_, ?_, ?_⟩
  · intro k
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h' : (k+1) % 2 = 1 := by omega
      simp only [h, h', Step, StepWith, Fintype.card_bool, ite_true, one_ne_zero, ite_false, Bgo]
      refine ⟨⟨fun G => if G = [false] then 1 else 0, ?_⟩, ?_⟩
      · intro G hG; simp at hG; rcases hG with rfl | rfl <;> simp [avg, M, go, dirac]
      · intro v hv
        have a := hv [false] (by simp); have b := hv [true] (by simp)
        simp [avg, M, go, dirac] at a b
        have b' : v [true] = 0 := by linarith
        have a' : v [false] = 1 := by rw [a, b']; norm_num
        have k1 : ¬ (c + 2⁻¹ ≤ 1) := by simp only [c]; linarith
        intro s; cases s <;> simp [pick, Q, lift, M, dirac, stay, a', b', k1]
    · have h' : (k+1) % 2 = 0 := by omega
      simp only [h, h', Step, StepWith, Fintype.card_bool, ite_true, one_ne_zero, ite_false, Bst]
      refine ⟨⟨fun _ => c, ?_⟩, ?_⟩
      · intro G hG; simp at hG; subst hG; simp [avg, M, stay, dirac]; ring
      · intro v hv s
        have k1 : c ≤ 1 := hc.2
        cases s <;> simp [pick, Q, lift, M, dirac, go, k1]
  · intro k; simp
  · intro h; have := congrFun h false; simp [go, stay] at this

/-! ### The three-state model: γ = 9/10, ε = 3/2 -/

def rew (s : Fin 3) (a : Bool) : ℝ :=
  if a then ![1/2, 7/8, 3/4] s else ![1/8, 1/8, 7/8] s
def dest (s : Fin 3) (a : Bool) : Fin 3 := if a then ![1, 0, 1] s else ![1, 2, 2] s

def model : MDP (Fin 3) Bool where
  r := rew
  P s a := dirac (dest s a)
  r_mem := by intro s a; fin_cases s <;> cases a <;> norm_num [rew]
  P_nonneg := by intro s a t; unfold dirac; split <;> norm_num
  P_sum := by intro s a; exact dirac_sum _

theorem model_r (s a) : model.r s a = rew s a := rfl
theorem model_P (s a) : model.P s a = dirac (dest s a) := rfl

/-- Policies (1,0,0) and (1,1,0). -/
def pA : Fin 3 → Bool := ![true, false, false]
def pB : Fin 3 → Bool := ![true, true, false]

/-! Evaluation table, so that `simp` never has to compute with vectors. -/
@[simp] theorem two_eq (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
@[simp] theorem f01 : ((0:Fin 3) = 1) = False := by decide
@[simp] theorem f02 : ((0:Fin 3) = 2) = False := by decide
@[simp] theorem f10 : ((1:Fin 3) = 0) = False := by decide
@[simp] theorem f12 : ((1:Fin 3) = 2) = False := by decide
@[simp] theorem f20 : ((2:Fin 3) = 0) = False := by decide
@[simp] theorem f21 : ((2:Fin 3) = 1) = False := by decide
@[simp] theorem pA0 : pA 0 = true := rfl
@[simp] theorem pA1 : pA 1 = false := rfl
@[simp] theorem pA2 : pA 2 = false := rfl
@[simp] theorem pB0 : pB 0 = true := rfl
@[simp] theorem pB1 : pB 1 = true := rfl
@[simp] theorem pB2 : pB 2 = false := rfl
@[simp] theorem rew0t : rew 0 true = 1/2 := rfl
@[simp] theorem dest0t : dest 0 true = 1 := rfl
@[simp] theorem rew1t : rew 1 true = 7/8 := rfl
@[simp] theorem dest1t : dest 1 true = 0 := rfl
@[simp] theorem rew2t : rew 2 true = 3/4 := rfl
@[simp] theorem dest2t : dest 2 true = 1 := rfl
@[simp] theorem rew0f : rew 0 false = 1/8 := rfl
@[simp] theorem dest0f : dest 0 false = 1 := rfl
@[simp] theorem rew1f : rew 1 false = 1/8 := rfl
@[simp] theorem dest1f : dest 1 false = 2 := rfl
@[simp] theorem rew2f : rew 2 false = 7/8 := rfl
@[simp] theorem dest2f : dest 2 false = 2 := rfl

/-- The operator on this model, with transport already evaluated. -/
theorem metric_succ (p : Fin 3 → Bool) (n : ℕ) (s t : Fin 3) :
    metric model (9/10) p (n+1) s t =
      |rew s (p s) - rew t (p t)| + 9/10 * metric model (9/10) p n (dest s (p s)) (dest t (p t)) := by
  simp only [metric, model_P, model_r, W1_dirac]

theorem metric_zero (p : Fin 3 → Bool) (s t : Fin 3) : metric model (9/10) p 0 s t = 0 := rfl

theorem bisim_iff (p : Fin 3 → Bool) (d : Fin 3 → Fin 3 → ℝ) :
    IsBisim model (9/10) p d ↔
      ∀ s t, d s t = |rew s (p s) - rew t (p t)| + 9/10 * d (dest s (p s)) (dest t (p t)) := by
  simp only [IsBisim, model_P, model_r, W1_dirac]

theorem metric_diag (p : Fin 3 → Bool) (n : ℕ) (s : Fin 3) : metric model (9/10) p n s s = 0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [metric_succ, ih]; simp

theorem blocks_split (d : Fin 3 → Fin 3 → ℝ) (e : ℝ) (h0 : ∀ s, d s s ≤ e)
    (h1 : ∀ s t, s ≠ t → e < d s t) : blocks d e 3 [0,1,2] = [[0],[1],[2]] := by
  have n1 : ∀ s, nbrs d e s = 1 := by
    intro s
    have : (Finset.univ.filter fun t => d s t ≤ e) = {s} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; by_contra hne; exact absurd (h1 s t (Ne.symm hne)) (not_lt.2 h)
      · rintro rfl; exact h0 _
    simp [nbrs, this]
  have a01 := h1 0 1 (by decide); have a02 := h1 0 2 (by decide)
  have a12 := h1 1 2 (by decide)
  simp [blocks, pick, n1, List.filter, a12, not_le.2 a01, not_le.2 a02, not_le.2 a12]

theorem blocks_merge (d : Fin 3 → Fin 3 → ℝ) (e : ℝ) (h : ∀ s t, d s t ≤ e) :
    blocks d e 3 [0,1,2] = [[0,1,2]] := by
  have p : pick (nbrs d e) [0,1,2] = some 0 := by simp [pick, nbrs, h]
  rw [blocks, p]; simp [List.filter, h, blocks, pick]

/-- Any table that merges everything sends (1,0,0) to (1,1,0). -/
theorem step_A (d : Fin 3 → Fin 3 → ℝ) (h : ∀ s t, d s t ≤ 3/2) :
    StepWith d model (9/10) (3/2) [0,1,2] [false,true] pA pB := by
  simp only [StepWith, Fintype.card_fin, blocks_merge d _ h]
  constructor
  · refine ⟨fun _ => 5, ?_⟩
    intro G hG; simp only [List.mem_singleton] at hG; subst hG
    norm_num [avg, model_r, model_P, dirac]
  · intro v hv s
    have a := hv [0,1,2] (by simp)
    norm_num [avg, model_r, model_P, dirac] at a
    have a' : v [0,1,2] = 5 := by linarith
    fin_cases s <;>
      norm_num [pick, Q, lift, model_r, model_P, dirac_dot, a']

/-- Any table that separates all three states sends (1,1,0) to (1,0,0). -/
theorem step_B (d : Fin 3 → Fin 3 → ℝ) (h0 : ∀ s, d s s ≤ 3/2) (h1 : ∀ s t, s ≠ t → 3/2 < d s t) :
    StepWith d model (9/10) (3/2) [0,1,2] [false,true] pB pA := by
  simp only [StepWith, Fintype.card_fin, blocks_split d _ h0 h1]
  constructor
  · refine ⟨fun G => if G = [0] then 515/76 else if G = [1] then 265/38 else 35/4, ?_⟩
    intro G hG; simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
    rcases hG with rfl | rfl | rfl <;>
      norm_num [avg, model_r, model_P, dirac]
  · intro v hv s
    have a := hv [0] (by simp); have b := hv [1] (by simp); have c := hv [2] (by simp)
    norm_num [avg, model_r, model_P, dirac] at a b c
    have a' : v [0] = 515/76 := by linarith
    have b' : v [1] = 265/38 := by linarith
    have c' : v [2] = 35/4 := by linarith
    fin_cases s <;>
      norm_num [pick, Q, lift, model_r, model_P, dirac_dot, a', b', c']

/-- Policy (1,0,0): every iterate merges. -/
theorem small_A (n : ℕ) (s t : Fin 3) : metric model (9/10) pA n s t ≤
    if s = t then 0 else if s = 0 ∨ t = 0 then 21/20 else 3/4 := by
  induction n generalizing s t with
  | zero => simp only [metric]; split_ifs <;> norm_num
  | succ n ih =>
    rw [metric_succ]
    have h := ih (dest s (pA s)) (dest t (pA t))
    fin_cases s <;> fin_cases t <;>
      norm_num [abs_of_pos, abs_of_neg] at h ⊢ <;> linarith

def dA (s t : Fin 3) : ℝ := if s = t then 0 else if s = 0 ∨ t = 0 then 21/20 else 3/4
def dB (s t : Fin 3) : ℝ :=
  if s = t then 0 else if s = 2 ∨ t = 2 then (if s = 0 ∨ t = 0 then 75/38 else 135/76) else 15/4

/-- Policy (1,1,0): after 2m steps the table is the exact one times 1 - γ^(2m). -/
theorem even_B (m : ℕ) (s t : Fin 3) :
    metric model (9/10) pB (2*m) s t = (1 - (81/100)^m) * dB s t := by
  induction m generalizing s t with
  | zero => simp [metric]
  | succ m ih =>
    rw [show 2 * (m+1) = 2 * m + 1 + 1 by ring, metric_succ, metric_succ, ih]
    fin_cases s <;> fin_cases t <;> norm_num [dB, abs_of_pos, abs_of_neg, pow_succ] <;> ring

/-- Policy (1,1,0): every iterate from 18 on separates all states. -/
theorem large_B (m : ℕ) (s t : Fin 3) (hst : s ≠ t) :
    (if s = 2 ∨ t = 2 then (if s = 0 ∨ t = 0 then 167/100 else 1503/1000) else 16/10)
      ≤ metric model (9/10) pB (m+18) s t := by
  induction m generalizing s t with
  | zero =>
    rw [show 0 + 18 = 2 * 9 by norm_num, even_B]
    fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | norm_num [dB]
  | succ m ih =>
    rw [show m + 1 + 18 = (m + 18) + 1 by ring, metric_succ]
    fin_cases s <;> fin_cases t <;>
      first
      | exact absurd rfl hst
      | (have h01 := ih 0 1 (by decide); have h10 := ih 1 0 (by decide)
         have h02 := ih 0 2 (by decide); have h20 := ih 2 0 (by decide)
         have h12 := ih 1 2 (by decide); have h21 := ih 2 1 (by decide)
         norm_num [abs_of_pos, abs_of_neg] at h01 h10 h02 h20 h12 h21 ⊢
         linarith)

theorem fix_A (d) : IsBisim model (9/10) pA d ↔ d = dA := by
  rw [bisim_iff]; constructor
  · intro h
    have h00 := h 0 0; have h01 := h 0 1; have h02 := h 0 2
    have h10 := h 1 0; have h11 := h 1 1; have h12 := h 1 2
    have h20 := h 2 0; have h21 := h 2 1; have h22 := h 2 2
    norm_num [abs_of_pos, abs_of_neg] at h00 h01 h02 h10 h11 h12 h20 h21 h22
    funext s t; fin_cases s <;> fin_cases t <;> norm_num [dA] <;> linarith
  · rintro rfl s t
    fin_cases s <;> fin_cases t <;> norm_num [dA, abs_of_pos, abs_of_neg]

theorem fix_B (d) : IsBisim model (9/10) pB d ↔ d = dB := by
  rw [bisim_iff]; constructor
  · intro h
    have h00 := h 0 0; have h01 := h 0 1; have h02 := h 0 2
    have h10 := h 1 0; have h11 := h 1 1; have h12 := h 1 2
    have h20 := h 2 0; have h21 := h 2 1; have h22 := h 2 2
    norm_num [abs_of_pos, abs_of_neg] at h00 h01 h02 h10 h11 h12 h20 h21 h22
    funext s t; fin_cases s <;> fin_cases t <;> norm_num [dB] <;> linarith
  · rintro rfl s t
    fin_cases s <;> fin_cases t <;> norm_num [dB, abs_of_pos, abs_of_neg]

theorem pseudo_A : IsPseudometric dA := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s; fin_cases s <;> norm_num [dA]
  · intro s t; fin_cases s <;> fin_cases t <;> norm_num [dA]
  · intro s t; fin_cases s <;> fin_cases t <;> norm_num [dA]
  · intro s t u; fin_cases s <;> fin_cases t <;> fin_cases u <;> norm_num [dA]

theorem pseudo_B : IsPseudometric dB := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s; fin_cases s <;> norm_num [dB]
  · intro s t; fin_cases s <;> fin_cases t <;> norm_num [dB]
  · intro s t; fin_cases s <;> fin_cases t <;> norm_num [dB]
  · intro s t u; fin_cases s <;> fin_cases t <;> fin_cases u <;> norm_num [dB]

/-- One finite MDP, one discount, one radius, one policy sequence of exact period two. It is the
sequence of the procedure for every number n ≥ 18 of metric steps, and also when each round uses
the exact policy bisimulation metric (the unique fixed point, which is a pseudometric). -/
def StrongTarget : Prop :=
  ∃ (m : MDP (Fin 3) Bool) (g e : ℝ) (p : ℕ → Fin 3 → Bool), 0 < g ∧ g < 1 ∧ 0 < e ∧
    (∀ k, p (k+2) = p k) ∧ (∀ k, p (k+1) ≠ p k) ∧
    (∀ n, 18 ≤ n → ∀ k,
      Step m g e n [0,1,2] [false,true] (p k) (p (k+1))) ∧
    (∀ k, ∃ d, IsBisim m g (p k) d ∧ IsPseudometric d ∧ (∀ d', IsBisim m g (p k) d' → d' = d) ∧
      StepWith d m g e [0,1,2] [false,true] (p k) (p (k+1)))

theorem strong_cycle : StrongTarget := by
  have ne : pB ≠ pA := by intro h; have := congrFun h 1; simp at this
  refine ⟨model, 9/10, 3/2, fun k => if k % 2 = 0 then pA else pB, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_, ?_⟩
  · intro k; simp
  · intro k
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h' : (k+1) % 2 = 1 := by omega
      simpa [h, h'] using ne
    · have h' : (k+1) % 2 = 0 := by omega
      simpa [h, h'] using ne.symm
  · intro n hn k
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h' : (k+1) % 2 = 1 := by omega
      simp only [Step, h, h', ite_true, one_ne_zero, ite_false]
      apply step_A; intro s t
      refine (small_A n s t).trans ?_
      split_ifs <;> norm_num
    · have h' : (k+1) % 2 = 0 := by omega
      simp only [Step, h, h', ite_true, one_ne_zero, ite_false]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 18 := ⟨n - 18, by omega⟩
      apply step_B
      · intro s; rw [metric_diag]; norm_num
      · intro s t hst
        refine lt_of_lt_of_le ?_ (large_B m s t hst)
        split_ifs <;> norm_num
  · intro k
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h' : (k+1) % 2 = 1 := by omega
      simp only [h, h', ite_true, one_ne_zero, ite_false]
      refine ⟨dA, (fix_A dA).2 rfl, pseudo_A, fun d' hd => (fix_A d').1 hd, step_A _ ?_⟩
      intro s t; fin_cases s <;> fin_cases t <;> norm_num [dA]
    · have h' : (k+1) % 2 = 0 := by omega
      simp only [h, h', ite_true, one_ne_zero, ite_false]
      refine ⟨dB, (fix_B dB).2 rfl, pseudo_B, fun d' hd => (fix_B d').1 hd, step_B _ ?_ ?_⟩
      · intro s; rw [pseudo_B.1]; norm_num
      · intro s t hst
        fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | norm_num [dB]
end FRL150

example : FRL150.Target := FRL150.cycle_all_n
#print axioms FRL150.cycle_all_n

example : FRL150.StrongTarget := FRL150.strong_cycle
#print axioms FRL150.strong_cycle

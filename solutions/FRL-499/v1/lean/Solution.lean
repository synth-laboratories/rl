import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.Hindsight499

noncomputable section

-- Each state, command and action is a bit. An action names the next state.
-- A row records the probability of false, the left state.
abbrev Policy := Bool → Bool → ℝ

def prob (x : ℝ) (i : Bool) : ℝ := if i then 1 - x else x

def valid (π : Policy) : Prop := ∀ c s, 0 ≤ π c s ∧ π c s ≤ 1

def old : Policy := fun c s =>
  if c then (if s then 1 / 8 else 1 / 2)
  else (if s then 3 / 4 else 1 / 4)

def pick (g s : Bool) : Bool := if g then s else !s

def point (s : Bool) : ℝ := if s then 0 else 1

def actor : Policy := fun g s => point (pick g s)

def γ : ℝ := 24 / 25
def uniform : ℝ := 1 / 2

def coord (i : Bool) : ℝ := if i then 1 else 0

def kernel (σ : ℝ) (s g : Bool) : ℝ :=
  Real.exp (-((coord s - coord g) ^ 2) / (2 * σ ^ 2))

def cross (σ : ℝ) : ℝ := Real.exp (-1 / (2 * σ ^ 2))

lemma off_diag (σ : ℝ) (hσ : 0 < σ) : 0 < cross σ ∧ cross σ < 1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

lemma gaussian (σ : ℝ) (s g : Bool) :
    kernel σ s g = if s = g then 1 else cross σ := by
  cases s <;> cases g <;> norm_num [kernel, coord, cross]

lemma old_valid : valid old := by
  intro c s
  cases c <;> cases s <;> norm_num [old]

lemma actor_valid : valid actor := by
  intro g s
  cases g <;> cases s <;> norm_num [actor, pick, point]

-- The command remains fixed through this recursion. The initial probability
-- of the left state is x. The policy chooses the next state at every step.
def left (π : Policy) (c : Bool) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 =>
    left π c x n * π c false + (1 - left π c x n) * π c true

def occ (π : Policy) (c : Bool) (x : ℝ) : ℝ :=
  ((1 - γ) * x + γ * π c true) / (1 - γ * (π c false - π c true))

def mass (n : ℕ) : ℝ := (1 - γ) * γ ^ n

end

end FrontierRL.Hindsight499
namespace FrontierRL.Hindsight499

noncomputable section

theorem clock : HasSum mass 1 := by
  have h := hasSum_geometric_of_lt_one (r := γ) (by norm_num [γ]) (by norm_num [γ])
  convert h.mul_left (1 - γ) using 1
  norm_num [γ]

lemma bounds {π : Policy} (hπ : valid π) (c : Bool) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1)
    (n : ℕ) : 0 ≤ left π c x n ∧ left π c x n ≤ 1 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [left]
    have hr := sub_nonneg.mpr ih.2
    constructor
    · exact add_nonneg (mul_nonneg ih.1 (hπ c false).1) (mul_nonneg hr (hπ c true).1)
    · have hl := mul_le_mul_of_nonneg_left (hπ c false).2 ih.1
      have ht := mul_le_mul_of_nonneg_left (hπ c true).2 hr
      linarith

theorem geometric_law {π : Policy} (hπ : valid π) (c : Bool) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    HasSum (fun n => mass n * left π c x n) (occ π c x) := by
  have hm (n : ℕ) : 0 ≤ mass n := by unfold mass γ; positivity
  have h := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (hm n) (bounds hπ c hx n).1)
    (fun n => mul_le_of_le_one_right (hm n) (bounds hπ c hx n).2)
    clock.summable
  let m := ∑' n, mass n * left π c x n
  have hs : HasSum (fun n => mass n * left π c x n) m := h.hasSum
  have tail := (hasSum_nat_add_iff' 1).mpr hs
  have rhs : HasSum (fun n => mass (n + 1) * left π c x (n + 1))
      (γ * (m * π c false + (1 - m) * π c true)) := by
    convert ((hs.mul_right (π c false)).add
      ((clock.sub hs).mul_right (π c true))).mul_left γ using 1
    funext n
    rw [left]
    simp only [mass, pow_succ]
    ring
  have eq := tail.unique rhs
  simp only [Finset.range_one, Finset.sum_singleton, mass, pow_zero, mul_one, left] at eq
  have den : 0 < 1 - γ * (π c false - π c true) := by
    unfold γ
    linarith [(hπ c false).2, (hπ c true).1]
  have eqm : m = occ π c x := by
    apply (eq_div_iff den.ne').mpr
    linarith
  rwa [← eqm]

-- The independent uniform command supplies the first factor. Each state-action
-- pair is drawn at a geometric time under that command, before the policy changes.
def joint (c s a : Bool) : ℝ :=
  uniform * prob (occ old c uniform) s * prob (old c s) a

def marginal (s a : Bool) := joint false s a + joint true s a

def posterior (c s a : Bool) := joint c s a / marginal s a

theorem replay_law (c s a : Bool) :
    HasSum (fun n => mass n * (uniform * prob (left old c uniform n) s * prob (old c s) a))
      (joint c s a) := by
  have ht := geometric_law old_valid c (x := uniform) (by norm_num [uniform])
  have state : HasSum (fun n => mass n * prob (left old c uniform n) s)
      (prob (occ old c uniform) s) := by
    cases s
    · exact ht
    · convert clock.sub ht using 1
      funext n
      simp [prob, mul_sub]
  convert (state.mul_left uniform).mul_right (prob (old c s) a) using 1
  funext n
  ring

theorem full (c s a : Bool) : 0 < joint c s a := by
  cases c <;> cases s <;> cases a <;> norm_num [joint, occ, uniform, γ, prob, old]

lemma posterior_sum (s a : Bool) : posterior false s a + posterior true s a = 1 := by
  have hm := add_pos (full false s a) (full true s a)
  unfold posterior marginal
  rw [← add_div, div_self hm.ne']

end

end FrontierRL.Hindsight499
namespace FrontierRL.Hindsight499

noncomputable section

-- Given a probability p of being on the left, take the expected kernel value.
def benefit (σ : ℝ) (g : Bool) (p : ℝ) :=
  p * kernel σ false g + (1 - p) * kernel σ true g

def value (σ : ℝ) (π : Policy) (c s g : Bool) : ℝ :=
  benefit σ g (occ π c (point s))

def actionValue (σ : ℝ) (c s a g : Bool) : ℝ :=
  (1 - γ) * kernel σ s g + γ * value σ old c a g

-- Start in s and follow π with fixed command c.
theorem value_law (σ : ℝ) {π : Policy} (hπ : valid π) (c s g : Bool) :
    HasSum (fun n => mass n * benefit σ g (left π c (point s) n)) (value σ π c s g) := by
  have hl := geometric_law hπ c (x := point s) (by cases s <;> norm_num [point])
  convert (hl.mul_right (kernel σ false g)).add
    ((clock.sub hl).mul_right (kernel σ true g)) using 1
  funext n
  unfold benefit
  ring

-- Taking a once puts the system at a on the next step. Time zero still pays.
def forced (c s a : Bool) : ℕ → ℝ
  | 0 => point s
  | n + 1 => left old c (point a) n

theorem action_law (σ : ℝ) (c s a g : Bool) :
    HasSum (fun n => mass n * benefit σ g (forced c s a n)) (actionValue σ c s a g) := by
  rw [← hasSum_nat_add_iff' 1]
  convert (value_law σ old_valid c a g).mul_left γ using 1
  · funext n
    simp only [forced, mass, pow_succ]
    ring
  · cases s <;> simp [actionValue, forced, mass, point, benefit]

def score (σ : ℝ) (s a g : Bool) : ℝ :=
  posterior false s a * actionValue σ false s a g +
  posterior true s a * actionValue σ true s a g

def objective (σ : ℝ) (π : Policy) : ℝ :=
  uniform * (uniform * value σ π false false false + uniform * value σ π false true false) +
  uniform * (uniform * value σ π true false true + uniform * value σ π true true true)

def greedy (σ : ℝ) (π : Policy) : Prop := valid π ∧
  ∀ g s a, 0 < prob (π g s) a → ∀ b, score σ s b g ≤ score σ s a g

end

end FrontierRL.Hindsight499
namespace FrontierRL.Hindsight499

noncomputable section

-- Posterior probability of the left state on a fresh geometric clock after
-- the chosen action. This quantity contains the whole action ranking.
def future (s a : Bool) : ℝ :=
  posterior false s a * occ old false (point a) +
  posterior true s a * occ old true (point a)

lemma response (σ : ℝ) (s a g : Bool) :
    score σ s a g =
      (1 - γ) * kernel σ s g + γ * benefit σ g (future s a) := by
  have h : posterior true s a = 1 - posterior false s a := by linarith [posterior_sum s a]
  unfold score actionValue value benefit future
  rw [h]
  ring

theorem ranking :
    future false false = 289/740 ∧ future false true = 7689/18352 ∧
    future true false = 8221/17908 ∧ future true true = 9547/40848 := by
  norm_num [future, posterior, marginal, joint, uniform, old, occ, point, prob, γ]

def margin (s : Bool) : ℝ := if s then 1113809/4942608 else 2609/91760

theorem score_gap (σ : ℝ) (g s : Bool) :
    score σ s (pick g s) g - score σ s (!(pick g s)) g =
    γ * (1 - cross σ) * margin s := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := ranking
  rw [response, response]
  cases g <;> cases s <;>
    simp [pick, benefit, gaussian, margin, h₀, h₁, h₂, h₃] <;> ring

theorem strict (σ : ℝ) (hσ : 0 < σ) (g s : Bool) :
    score σ s (!(pick g s)) g < score σ s (pick g s) g := by
  apply sub_pos.mp
  rw [score_gap]
  have h := sub_pos.mpr (off_diag σ hσ).2
  have hγ : 0 < γ := by norm_num [γ]
  have hm : 0 < margin s := by cases s <;> norm_num [margin]
  exact mul_pos (mul_pos hγ h) hm

theorem unique (σ : ℝ) (hσ : 0 < σ) (π : Policy) : greedy σ π ↔ π = actor := by
  constructor
  · rintro ⟨hv, h⟩
    funext g s
    have lost : prob (π g s) (!(pick g s)) ≤ 0 := by
      by_contra! hp
      exact (strict σ hσ g s).not_ge (h g s _ hp (pick g s))
    have hl := hv g s
    unfold actor
    cases he : pick g s <;> simp [prob, he, point] at lost ⊢ <;> linarith
  · rintro rfl
    refine ⟨actor_valid, ?_⟩
    intro g s a hp b
    have hs := strict σ hσ g s
    unfold actor at hp
    cases he : pick g s <;> cases a <;> cases b <;>
      simp [he, prob, point] at hp hs ⊢ <;> exact hs.le

end

end FrontierRL.Hindsight499
namespace FrontierRL.Hindsight499

noncomputable section

-- Compare two actions under the same distribution of commands.
def commonScore (σ w : ℝ) (s a g : Bool) :=
  w * actionValue σ false s a g + (1 - w) * actionValue σ true s a g

theorem common_ranking (σ w : ℝ) (hσ : 0 < σ) (hw : 0 ≤ w ∧ w ≤ 1) (s g : Bool) :
    commonScore σ w s (!g) g < commonScore σ w s g g := by
  have eq : commonScore σ w s g g - commonScore σ w s (!g) g =
      γ * (1 - cross σ) * (w / 37 + (1 - w) / 16) := by
    cases g <;>
      norm_num [commonScore, actionValue, value, benefit, gaussian, occ, point, old, γ] <;> ring
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (mul_pos (by norm_num [γ]) (sub_pos.mpr (off_diag σ hσ).2)) (by linarith [hw.2])

def aim : Policy := fun g _ => point g

theorem exact_values (σ : ℝ) :
    objective σ old = cross σ + (1 - cross σ) * (41/64) ∧
    objective σ actor = cross σ + (1 - cross σ) / 2 ∧
    objective σ aim = cross σ + (1 - cross σ) * (49/50) := by
  norm_num [objective, uniform, value, benefit, gaussian, occ, point, old, actor, pick, aim, γ]
  constructor
  · ring
  constructor <;> ring

theorem loss (σ : ℝ) (hσ : 0 < σ) (π : Policy) (hπ : greedy σ π) :
    objective σ old - objective σ π = 9 / 64 * (1 - cross σ) ∧
    objective σ π < objective σ old ∧ objective σ old < objective σ aim := by
  rw [(unique σ hσ π).mp hπ]
  obtain ⟨h₀, h₁, h₂⟩ := exact_values σ
  rw [h₀, h₁, h₂]
  have h := (off_diag σ hσ).2
  refine ⟨by ring, by linarith, by linarith⟩

end

end FrontierRL.Hindsight499
namespace FrontierRL.Hindsight499.Certificate

def admissible : Prop :=
  0 < γ ∧ γ < 1 ∧ uniform = 1/2 ∧ Function.Injective coord ∧
  valid old ∧ valid actor ∧ valid aim ∧
  (∀ c s a, 0 < prob (old c s) a) ∧
  (∀ c s, prob (old c s) false + prob (old c s) true = 1)

theorem checkedInstance : admissible := by
  refine ⟨by norm_num [γ], by norm_num [γ], rfl, ?_, old_valid, actor_valid, ?_, ?_, ?_⟩
  · intro a b
    cases a <;> cases b <;> norm_num [coord]
  · intro g s
    cases g <;> norm_num [aim, point]
  · intro c s a
    cases c <;> cases s <;> cases a <;> norm_num [old, prob]
  · intro c s
    simp [prob]

def geometric : Prop := HasSum mass 1 ∧
  ∀ (π : Policy), valid π → ∀ c x, 0 ≤ x ∧ x ≤ 1 →
    HasSum (fun n => mass n * left π c x n) (occ π c x)

theorem checkedGeometric : geometric := ⟨clock, fun _ h c _ hx => geometric_law h c hx⟩

def replay : Prop := ∀ c s a, 0 < joint c s a ∧
  HasSum (fun n => mass n * (uniform * prob (left old c uniform n) s * prob (old c s) a))
    (joint c s a) ∧ posterior false s a + posterior true s a = 1

theorem checkedReplay : replay :=
  fun c s a => ⟨full c s a, replay_law c s a, posterior_sum s a⟩

def discountedReturn : Prop :=
  ∀ σ π, valid π → ∀ c s g,
    HasSum (fun n => mass n * benefit σ g (left π c (point s) n)) (value σ π c s g)

theorem checkedReturn : discountedReturn := fun σ _ h => value_law σ h

def firstAction : Prop :=
  ∀ σ c s a g,
    HasSum (fun n => mass n * benefit σ g (forced c s a n)) (actionValue σ c s a g)

theorem checkedAction : firstAction := action_law

def preference : Prop :=
  ∀ σ, 0 < σ → ∀ g s, score σ s (!(pick g s)) g < score σ s (pick g s) g ∧
    score σ s (pick g s) g - score σ s (!(pick g s)) g = γ * (1 - cross σ) * margin s

theorem checkedPreference : preference :=
  fun σ h g s => ⟨strict σ h g s, score_gap σ g s⟩

def maximizer : Prop := ∀ σ, 0 < σ → ∀ π, greedy σ π ↔ π = actor

theorem checkedUnique : maximizer := unique

def fixedWeights : Prop :=
  ∀ σ w, 0 < σ → 0 ≤ w ∧ w ≤ 1 → ∀ s g,
    commonScore σ w s (!g) g < commonScore σ w s g g

theorem checkedControl : fixedWeights := common_ranking

def scores : Prop := ∀ σ,
  objective σ old = cross σ + (1 - cross σ) * (41/64) ∧
  objective σ actor = cross σ + (1 - cross σ) / 2 ∧
  objective σ aim = cross σ + (1 - cross σ) * (49/50)

theorem checkedScores : scores := exact_values

def counterexample : Prop :=
  ∀ σ, 0 < σ → greedy σ actor ∧ ∀ π, greedy σ π →
    objective σ old - objective σ π = 9 / 64 * (1 - cross σ) ∧
    objective σ π < objective σ old ∧ objective σ old < objective σ aim

theorem checkedCounterexample : counterexample :=
  fun σ h => ⟨(unique σ h actor).mpr rfl, loss σ h⟩

end FrontierRL.Hindsight499.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.Hindsight499.Certificate.admissible := FrontierRL.Hindsight499.Certificate.checkedInstance
#print axioms FrontierRL.Hindsight499.Certificate.checkedInstance
example : FrontierRL.Hindsight499.Certificate.geometric := FrontierRL.Hindsight499.Certificate.checkedGeometric
#print axioms FrontierRL.Hindsight499.Certificate.checkedGeometric
example : FrontierRL.Hindsight499.Certificate.replay := FrontierRL.Hindsight499.Certificate.checkedReplay
#print axioms FrontierRL.Hindsight499.Certificate.checkedReplay
example : FrontierRL.Hindsight499.Certificate.discountedReturn := FrontierRL.Hindsight499.Certificate.checkedReturn
#print axioms FrontierRL.Hindsight499.Certificate.checkedReturn
example : FrontierRL.Hindsight499.Certificate.firstAction := FrontierRL.Hindsight499.Certificate.checkedAction
#print axioms FrontierRL.Hindsight499.Certificate.checkedAction
example : FrontierRL.Hindsight499.Certificate.preference := FrontierRL.Hindsight499.Certificate.checkedPreference
#print axioms FrontierRL.Hindsight499.Certificate.checkedPreference
example : FrontierRL.Hindsight499.Certificate.maximizer := FrontierRL.Hindsight499.Certificate.checkedUnique
#print axioms FrontierRL.Hindsight499.Certificate.checkedUnique
example : FrontierRL.Hindsight499.Certificate.fixedWeights := FrontierRL.Hindsight499.Certificate.checkedControl
#print axioms FrontierRL.Hindsight499.Certificate.checkedControl
example : FrontierRL.Hindsight499.Certificate.scores := FrontierRL.Hindsight499.Certificate.checkedScores
#print axioms FrontierRL.Hindsight499.Certificate.checkedScores
example : FrontierRL.Hindsight499.Certificate.counterexample := FrontierRL.Hindsight499.Certificate.checkedCounterexample
#print axioms FrontierRL.Hindsight499.Certificate.checkedCounterexample

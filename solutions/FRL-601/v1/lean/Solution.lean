import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous level spacing under probability constraints

A level system is described by its consecutive gaps. Each interior row
contributes two inequalities. When one side is selected per row, a
geometric allocation from each end suffices. Choices are then merged by
affine interpolation. The nontermination analysis and the reduction to
these finite row systems are separate.
-/

open Finset
namespace OrderFloors
noncomputable section

abbrev Weights := ℕ → ℝ
abbrev Index := ℕ → ℕ
abbrev Keys := Finset ℕ

def UnitWeights (q : Weights) (s : Keys) :=
  ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1

def earlier (s : Keys) (r : Index) (j : ℕ) : Keys :=
  s.filter (fun i => r i < r j)

def mass (s : Keys) (r : Index) (q : Weights) (j : ℕ) :=
  (1 - q j) * ∏ i ∈ earlier s r j, q i

def telescope_stmt : Prop :=
  ∀ (r : Index) (q : Weights) (s : Keys), Set.InjOn r (s : Set ℕ) →
    (∑ j ∈ s, mass s r q j) = 1 - ∏ j ∈ s, q j

theorem telescope : telescope_stmt := by
  intro r q s
  induction s using Finset.induction_on_max_value r with
  | h0 =>
    intro _
    simp
  | step a t ha hmax ih =>
    intro hinj
    have inj : Set.InjOn r (t : Set ℕ) := by
      intro i hi j hj h
      exact hinj (mem_insert_of_mem hi) (mem_insert_of_mem hj) h
    have lt (i : ℕ) (hi : i ∈ t) : r i < r a := by
      refine lt_of_le_of_ne (hmax i hi) ?_
      intro h
      have eq : i = a := hinj (mem_insert_of_mem hi) (mem_insert_self _ _) h
      exact ha (eq ▸ hi)
    have past : earlier (insert a t) r a = t := by
      ext i
      simp only [earlier, mem_filter, mem_insert]
      constructor
      · rintro ⟨h, hia⟩
        rcases h with rfl | h
        · exact False.elim (lt_irrefl _ hia)
        · exact h
      · exact fun hi => ⟨Or.inr hi, lt i hi⟩
    have old : (∑ j ∈ t, mass (insert a t) r q j) = ∑ j ∈ t, mass t r q j := by
      refine sum_congr rfl ?_
      intro j hj
      have eq : earlier (insert a t) r j = earlier t r j := by
        ext i
        simp only [earlier, mem_filter, mem_insert]
        constructor
        · rintro ⟨h, hlt⟩
          rcases h with rfl | h
          · exact False.elim (not_lt_of_ge (hmax j hj) hlt)
          · exact ⟨h, hlt⟩
        · exact fun h => ⟨Or.inr h.1, h.2⟩
      unfold mass
      rw [eq]
    rw [sum_insert ha, old, ih inj, prod_insert ha]
    unfold mass
    rw [past]
    ring

def mass_nonneg_stmt : Prop :=
  ∀ (r : Index) (q : Weights) (s : Keys), UnitWeights q s →
    ∀ j ∈ s, 0 ≤ mass s r q j

theorem mass_nonneg : mass_nonneg_stmt := by
  intro r q s h j hj
  exact mul_nonneg (sub_nonneg.mpr (h j hj).2)
    (prod_nonneg fun i hi => (h i (mem_filter.mp hi).1).1)

def subset_mass_stmt : Prop :=
  ∀ (r : Index) (q : Weights) (s t : Keys), Set.InjOn r (s : Set ℕ) →
    UnitWeights q s → t ⊆ s → (∑ j ∈ t, mass s r q j) ≤ 1 - ∏ j ∈ t, q j

theorem subset_mass : subset_mass_stmt := by
  intro r q s t hinj hw hts
  have hinj' : Set.InjOn r (t : Set ℕ) := by
    intro i hi j hj e
    exact hinj (hts hi) (hts hj) e
  rw [← telescope r q t hinj']
  refine sum_le_sum ?_
  intro j hj
  have sub : earlier t r j ⊆ earlier s r j := by
    intro i hi
    obtain ⟨h, hlt⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hts h, hlt⟩
  have bound : (∏ i ∈ earlier s r j \ earlier t r j, q i) ≤ 1 := by
    apply prod_le_one
    · exact fun i hi => (hw i (mem_filter.mp (mem_sdiff.mp hi).1).1).1
    · exact fun i hi => (hw i (mem_filter.mp (mem_sdiff.mp hi).1).1).2
  have nonneg : 0 ≤ ∏ i ∈ earlier t r j, q i :=
    prod_nonneg fun i hi => (hw i (hts (mem_filter.mp hi).1)).1
  unfold mass
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hw j (hts hj)).2)
  rw [← Finset.prod_sdiff sub]
  exact mul_le_of_le_one_left nonneg bound

def consumed_stmt : Prop :=
  ∀ (r : Index) (q : Weights) (s : Keys), Set.InjOn r (s : Set ℕ) →
    ∀ j, (∑ i ∈ earlier s r j, mass s r q i) = 1 - ∏ i ∈ earlier s r j, q i

theorem consumed : consumed_stmt := by
  intro r q s hinj j
  have inj : Set.InjOn r (earlier s r j : Set ℕ) := by
    intro i hi k hk h
    exact hinj (mem_filter.mp hi).1 (mem_filter.mp hk).1 h
  rw [← telescope r q _ inj]
  refine sum_congr rfl ?_
  intro i hi
  have hlt : r i < r j := (mem_filter.mp hi).2
  have sub : earlier (earlier s r j) r i = earlier s r i := by
    ext k
    simp only [earlier, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hlt⟩, h.2⟩⟩
  unfold mass
  rw [sub]

/-- Keep one strongest requester at a slot, even in the presence of ties. -/
def select_rows_stmt : Prop :=
  ∀ (q : Weights) (s : Keys) (slot : Index),
    ∃ f : Index, (∀ j ∈ s.image slot,
      f j ∈ s ∧ slot (f j) = j ∧ ∀ i ∈ s, slot i = j → q (f j) ≤ q i) ∧
      Set.InjOn f (s.image slot : Set ℕ)

theorem select_rows : select_rows_stmt := by
  intro q s slot
  have pick : ∀ j : ℕ, ∃ i : ℕ, j ∈ s.image slot →
      i ∈ s ∧ slot i = j ∧ ∀ a ∈ s, slot a = j → q i ≤ q a := by
    intro j
    by_cases h : j ∈ s.image slot
    · obtain ⟨b, hb, e⟩ := mem_image.mp h
      let t := s.filter (fun a => slot a = j)
      obtain ⟨i, hi, hm⟩ := exists_min_image t q ⟨b, mem_filter.mpr ⟨hb, e⟩⟩
      exact ⟨i, fun _ => ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2,
        fun a ha ea => hm a (mem_filter.mpr ⟨ha, ea⟩)⟩⟩
    · exact ⟨0, fun hj => False.elim (h hj)⟩
  choose f hf using pick
  refine ⟨f, hf, ?_⟩
  intro i hi j hj e
  exact (hf i hi).2.1.symm.trans ((congrArg slot e).trans (hf j hj).2.1)

/-- A side only charges its own rows. The inequality must persist under
arbitrary extra nonnegative allocations to any of the gaps. -/
def Side (g s : Keys) (r slot : Index) (q z : Weights) : Prop :=
  (∀ j, 0 ≤ z j) ∧
  (∀ t : Keys, ∃ u ⊆ s, u.card ≤ t.card ∧
     (∑ j ∈ t, z j) ≤ 1 - ∏ i ∈ u, q i) ∧
  (∀ d : Weights, (∀ j ∈ g, z j ≤ d j) → ∀ i ∈ s,
     (1 - q i) * (1 - ∑ j ∈ earlier g r (slot i), d j) ≤ d (slot i))

def allocate_stmt : Prop :=
  ∀ (g s : Keys) (r slot : Index) (q : Weights),
    UnitWeights q s → Set.InjOn r (g : Set ℕ) → (∀ i ∈ s, slot i ∈ g) →
    ∃ z, Side g s r slot q z

theorem allocate : allocate_stmt := by
  intro g s r slot q hq hr hs
  obtain ⟨f, hf, inj⟩ := select_rows q s slot
  let a := s.image slot
  let p : Weights := fun j => q (f j)
  let z : Weights := fun j => if j ∈ a then mass a r p j else 0
  have sub : a ⊆ g := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact hs i hi
  have rank : Set.InjOn r (a : Set ℕ) := by
    intro i hi j hj e
    exact hr (sub hi) (sub hj) e
  have ok : UnitWeights p a := fun j hj => hq (f j) (hf j hj).1
  have nonneg : ∀ j, 0 ≤ z j := by
    intro j
    unfold z
    split
    · exact mass_nonneg r p a ok j ‹j ∈ a›
    · exact le_rfl
  refine ⟨z, nonneg, ?_, ?_⟩
  · intro t
    let u := t ∩ a
    have ua : u ⊆ a := inter_subset_right
    have ut : u ⊆ t := inter_subset_left
    have image : u.image f ⊆ s := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      exact (hf j (ua hj)).1
    refine ⟨u.image f, image, card_image_le.trans (card_le_card ut), ?_⟩
    have inj' : Set.InjOn f (u : Set ℕ) := by
      intro i hi j hj e
      exact inj (ua hi) (ua hj) e
    have cut : (∑ j ∈ t, z j) = ∑ j ∈ u, mass a r p j := by
      rw [← sum_subset ut (show ∀ j ∈ t, j ∉ u → z j = 0 from by
        intro j hj hju
        have ha : j ∉ a := fun h => hju (mem_inter.mpr ⟨hj,h⟩)
        exact if_neg ha)]
      exact sum_congr rfl fun j hj => if_pos (ua hj)
    rw [cut, prod_image inj']
    exact subset_mass r p a u rank ok ua
  · intro d hd i hi
    let j := slot i
    have hj : j ∈ a := mem_image_of_mem _ hi
    have small : earlier a r j ⊆ earlier g r j := by
      intro k hk
      exact mem_filter.mpr ⟨sub (mem_filter.mp hk).1, (mem_filter.mp hk).2⟩
    have bound : (∑ k ∈ earlier a r j, mass a r p k) ≤
        ∑ k ∈ earlier g r j, d k := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg small (f := d) ?_)
      · exact sum_le_sum fun k hk => (show mass a r p k = z k from
          (if_pos (mem_filter.mp hk).1).symm).le.trans (hd k (sub (mem_filter.mp hk).1))
      · exact fun k hk _ => (nonneg k).trans (hd k (mem_filter.mp hk).1)
    rw [consumed r p a rank j] at bound
    have hres : 0 ≤ ∏ k ∈ earlier a r j, p k :=
      prod_nonneg fun k hk => (ok k (mem_filter.mp hk).1).1
    have hp : p j ≤ q i := (hf j hj).2.2 i hi rfl
    calc
      _ ≤ (1 - q i) * (∏ k ∈ earlier a r j, p k) :=
        mul_le_mul_of_nonneg_left (by
          change 1 - (∑ k ∈ earlier g r j, d k) ≤ _
          linarith only [bound]) (sub_nonneg.mpr (hq i hi).2)
      _ ≤ (1 - p j) * (∏ k ∈ earlier a r j, p k) :=
        mul_le_mul_of_nonneg_right (by linarith) hres
      _ = z j := (if_pos hj).symm
      _ ≤ _ := hd j (sub hj)

def Budget (g s : Keys) (q : Weights) (D : ℝ) : Prop :=
  ∀ u ⊆ s, ∀ v ⊆ s, Disjoint u v →
    1 + ((g.card : ℝ) - u.card - v.card) * D ≤
      (∏ i ∈ u, q i) + (∏ i ∈ v, q i)

def envelope (D : ℝ) (z w : Weights) (j : ℕ) := max D (max (z j) (w j))

def sum_envelope_stmt : Prop :=
  ∀ (g : Keys) (D : ℝ) (z w : Weights), ∃ p t : Keys,
    (∑ j ∈ g, envelope D z w j) =
      ((g.card : ℝ) - p.card - t.card) * D + (∑ j ∈ p, z j) + ∑ j ∈ t, w j

theorem sum_envelope : sum_envelope_stmt := by
  intro g D z w
  let left (i : ℕ) := D < z i ∧ w i ≤ z i
  let right (i : ℕ) := D < w i ∧ z i < w i
  classical
  refine ⟨g.filter left, g.filter right, ?_⟩
  have point : ∀ j, envelope D z w j =
      D + (if left j then z j - D else 0) + (if right j then w j - D else 0) := by
    intro j
    unfold envelope left right
    by_cases hw : w j ≤ z j
    · rw [max_eq_left hw]
      by_cases hd : D < z j
      · rw [max_eq_right hd.le, if_pos ⟨hd,hw⟩, if_neg (fun h => (not_lt.mpr hw) h.2)]
        ring
      · rw [max_eq_left (le_of_not_gt hd), if_neg (fun h => hd h.1),
          if_neg (fun h => (not_lt.mpr hw) h.2)]
        ring
    · have h : z j < w j := lt_of_not_ge hw
      rw [max_eq_right h.le]
      by_cases hd : D < w j
      · rw [max_eq_right hd.le, if_neg (fun a => hw a.2), if_pos ⟨hd,h⟩]
        ring
      · rw [max_eq_left (le_of_not_gt hd), if_neg (fun a => hw a.2),
          if_neg (fun a => hd a.1)]
        ring
  simp_rw [point]
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
    sum_sub_distrib, sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul]
  ring

def envelope_bound_stmt : Prop :=
  ∀ (g s l h : Keys) (q z w : Weights) (r t a c : Index) (D : ℝ),
    0 ≤ D → Budget g s q D → l ⊆ s → h ⊆ s → Disjoint l h →
    Side g l r a q z → Side g h t c q w →
    (∑ j ∈ g, envelope D z w j) ≤ 1

theorem envelope_bound : envelope_bound_stmt := by
  intro g s l h q z w r t a c D hd hb hl hh hdis hz hw
  obtain ⟨p, v, e⟩ := sum_envelope g D z w
  obtain ⟨u, hu, hcu, hzu⟩ := hz.2.1 p
  obtain ⟨y, hy, hcy, hwy⟩ := hw.2.1 v
  have hb' := hb u (hu.trans hl) y (hy.trans hh) (hdis.mono hu hy)
  have le₁ : (u.card : ℝ) ≤ p.card := by exact_mod_cast hcu
  have le₂ : (y.card : ℝ) ≤ v.card := by exact_mod_cast hcy
  rw [e]
  linarith only [hb', hzu, hwy, mul_le_mul_of_nonneg_right le₁ hd,
    mul_le_mul_of_nonneg_right le₂ hd]

def fill_stmt : Prop :=
  ∀ (g : Keys) (m : Weights), g.Nonempty → (∑ j ∈ g, m j) ≤ 1 →
    ∃ d : Weights, (∑ j ∈ g, d j) = 1 ∧ ∀ j ∈ g, m j ≤ d j

theorem fill : fill_stmt := by
  intro g m hg hm
  obtain ⟨a, ha⟩ := hg
  let u := 1 - ∑ j ∈ g, m j
  refine ⟨fun j => m j + if a = j then u else 0, ?_, ?_⟩
  · rw [sum_add_distrib]
    simp [ha, u]
  · intro j _
    have h : 0 ≤ u := sub_nonneg.mpr hm
    change m j ≤ m j + if a = j then u else 0
    split
    · exact le_add_of_nonneg_right h
    · exact le_add_of_nonneg_right (le_refl 0)

def Simplex (g : Keys) (D : ℝ) (d : Weights) :=
  (∑ j ∈ g, d j) = 1 ∧ ∀ j ∈ g, D ≤ d j

def Request (g : Keys) (q : Weights) (r slot : Index) (i : ℕ) (d : Weights) :=
  (1 - q i) * (1 - ∑ j ∈ earlier g r (slot i), d j) ≤ d (slot i)

def selected_stmt : Prop :=
  ∀ (g s l h : Keys) (q : Weights) (r t a c : Index) (D : ℝ), g.Nonempty →
    0 ≤ D → Budget g s q D → UnitWeights q s →
    Set.InjOn r (g : Set ℕ) → Set.InjOn t (g : Set ℕ) →
    l ⊆ s → h ⊆ s → Disjoint l h → (∀ i ∈ l, a i ∈ g) → (∀ i ∈ h, c i ∈ g) →
    ∃ d, Simplex g D d ∧ (∀ i ∈ l, Request g q r a i d) ∧
      ∀ i ∈ h, Request g q t c i d

theorem selected : selected_stmt := by
  intro g s l h q r t a c D hg hd hb hq hr ht hl hh hdis ha hc
  obtain ⟨z, hz⟩ := allocate g l r a q (fun i hi => hq i (hl hi)) hr ha
  obtain ⟨w, hw⟩ := allocate g h t c q (fun i hi => hq i (hh hi)) ht hc
  have hm := envelope_bound g s l h q z w r t a c D hd hb hl hh hdis hz hw
  obtain ⟨d, total, bigger⟩ := fill g (envelope D z w) hg hm
  have low : ∀ j ∈ g, z j ≤ d j :=
    fun j hj => (le_max_left (z j) (w j)).trans ((le_max_right D _).trans (bigger j hj))
  have high : ∀ j ∈ g, w j ≤ d j :=
    fun j hj => (le_max_right (z j) (w j)).trans ((le_max_right D _).trans (bigger j hj))
  exact ⟨d, ⟨total, fun j hj => (le_max_left D _).trans (bigger j hj)⟩,
    hz.2.2 d low, hw.2.2 d high⟩

def blend (x y : Weights) (a : ℝ) : Weights := fun i => (1 - a)*x i + a*y i

def LinearScore (f : Weights → ℝ) : Prop :=
  ∀ (x y : Weights) (a : ℝ), f (blend x y a) = (1-a)*f x + a*f y

def blend_sum_stmt : Prop :=
  ∀ g : Keys, LinearScore (fun d => ∑ j ∈ g, d j)

theorem blend_sum : blend_sum_stmt := by
  intro g x y a
  simp only [blend, sum_add_distrib, mul_sum]

def blend_simplex_stmt : Prop :=
  ∀ (g : Keys) (D : ℝ) (x y : Weights) (a : ℝ),
    Simplex g D x → Simplex g D y → 0 ≤ a → a ≤ 1 → Simplex g D (blend x y a)

theorem blend_simplex : blend_simplex_stmt := by
  intro g D x y a hx hy h0 h1
  constructor
  · change (∑ j ∈ g, blend x y a j) = 1
    dsimp only [blend]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx.1, hy.1]
    ring
  · intro j hj
    unfold blend
    have lx := mul_le_mul_of_nonneg_left (hx.2 j hj) (sub_nonneg.mpr h1)
    have ly := mul_le_mul_of_nonneg_left (hy.2 j hj) h0
    linarith only [lx,ly]

def preserve_stmt : Prop :=
  ∀ (f : Weights → ℝ) (x y : Weights) (a : ℝ), LinearScore f →
    f x ≤ 0 → f y ≤ 0 → 0 ≤ a → a ≤ 1 → f (blend x y a) ≤ 0

theorem preserve : preserve_stmt := by
  intro f x y a hf hx hy h0 h1
  rw [hf x y a]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) hx)
    (mul_nonpos_of_nonneg_of_nonpos h0 hy)

/-- Interpolate the actual mean deficits, which are compatible at every point. -/
def crossing_stmt : Prop :=
  ∀ (g : Keys) (D : ℝ) (f h : Weights → ℝ) (x y : Weights),
    Simplex g D x → Simplex g D y → LinearScore f →
    (∀ d, Simplex g D d → f d + h d ≤ 0) → f x ≤ 0 → h y ≤ 0 →
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ f (blend x y a) ≤ 0 ∧ h (blend x y a) ≤ 0

theorem crossing : crossing_stmt := by
  intro g D f h x y hx hy hf hsum hfx hhy
  by_cases hfy : f y ≤ 0
  · have e : blend x y 1 = y := by
      funext j
      simp [blend]
    exact ⟨1, zero_le_one, le_rfl, by rw [e]; exact hfy, by rw [e]; exact hhy⟩
  have hp : 0 < f y - f x := by linarith
  let a := -f x / (f y - f x)
  have h0 : 0 ≤ a := div_nonneg (by linarith) hp.le
  have h1 : a ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have e : f (blend x y a) = 0 := by
    rw [hf x y a]
    unfold a
    field_simp
    ring
  have h := hsum _ (blend_simplex g D x y a hx hy h0 h1)
  exact ⟨a, h0, h1, e.le, by linarith only [h,e]⟩

abbrev Scores := ℕ → Weights → ℝ

def Achieve (g l h : Keys) (D : ℝ) (f k : Scores) :=
  ∃ d, Simplex g D d ∧ (∀ i ∈ l, f i d ≤ 0) ∧ ∀ i ∈ h, k i d ≤ 0

def Compatible (g s : Keys) (D : ℝ) (f k : Scores) :=
  ∀ i ∈ s, LinearScore (f i) ∧ LinearScore (k i) ∧
    ∀ d, Simplex g D d → f i d + k i d ≤ 0

def merge_one_stmt : Prop :=
  ∀ (g s l h : Keys) (D : ℝ) (f k : Scores) (j : ℕ),
    Compatible g s D f k → l ⊆ s → h ⊆ s → j ∈ l → j ∈ h →
    Achieve g l (h.erase j) D f k → Achieve g (l.erase j) h D f k →
    Achieve g l h D f k

theorem merge_one : merge_one_stmt := by
  intro g s l h D f k j hc hl hh jl jh left right
  obtain ⟨x, hx, fx, kx⟩ := left
  obtain ⟨y, hy, fy, ky⟩ := right
  obtain ⟨a, h0, h1, faj, kaj⟩ :=
    crossing g D (f j) (k j) x y hx hy (hc j (hl jl)).1
      (hc j (hl jl)).2.2 (fx j jl) (ky j jh)
  refine ⟨blend x y a, blend_simplex g D x y a hx hy h0 h1, ?_, ?_⟩
  · intro i hi
    by_cases e : i = j
    · exact e.symm ▸ faj
    · exact preserve (f i) x y a (hc i (hl hi)).1 (fx i hi)
        (fy i (mem_erase.mpr ⟨e,hi⟩)) h0 h1
  · intro i hi
    by_cases e : i = j
    · exact e.symm ▸ kaj
    · exact preserve (k i) x y a (hc i (hh hi)).2.1
        (kx i (mem_erase.mpr ⟨e,hi⟩)) (ky i hi) h0 h1

def merge_all_stmt : Prop :=
  ∀ (g s : Keys) (D : ℝ) (f k : Scores), Compatible g s D f k →
    (∀ l ⊆ s, ∀ h ⊆ s, Disjoint l h → Achieve g l h D f k) →
    Achieve g s s D f k

theorem merge_all : merge_all_stmt := by
  intro g s D f k hc hbase
  have aux : ∀ t : Keys, ∀ l ⊆ s, ∀ h ⊆ s, l ∩ h ⊆ t → Achieve g l h D f k := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro l hl h hh hu
      refine hbase l hl h hh (disjoint_left.mpr ?_)
      intro i hi he
      exact notMem_empty i (hu (mem_inter.mpr ⟨hi,he⟩))
    | @insert j t _ ih =>
      intro l hl h hh hu
      by_cases hj : j ∈ l ∩ h
      · obtain ⟨jl,jh⟩ := mem_inter.mp hj
        refine merge_one g s l h D f k j hc hl hh jl jh ?_ ?_
        · refine ih l hl (h.erase j) ((erase_subset _ _).trans hh) ?_
          intro i hi
          obtain ⟨il,e⟩ := mem_inter.mp hi
          obtain ⟨hne,ir⟩ := mem_erase.mp e
          exact (mem_insert.mp (hu (mem_inter.mpr ⟨il,ir⟩))).resolve_left hne
        · refine ih (l.erase j) ((erase_subset _ _).trans hl) h hh ?_
          intro i hi
          obtain ⟨e,ir⟩ := mem_inter.mp hi
          obtain ⟨hne,il⟩ := mem_erase.mp e
          exact (mem_insert.mp (hu (mem_inter.mpr ⟨il,ir⟩))).resolve_left hne
      · refine ih l hl h hh ?_
        intro i hi
        exact (mem_insert.mp (hu hi)).resolve_left (fun e => hj (e ▸ hi))
  exact aux s s (Subset.refl _) s (Subset.refl _) inter_subset_left

def lvl (d : Weights) (j : ℕ) := ∑ i ∈ range j, d i
def backwards (b j : ℕ) := b - j

def levels_stmt : Prop :=
  ∀ (b : ℕ) (D : ℝ) (d : Weights), 0 ≤ D → Simplex (range b) D d →
    lvl d 0 = 0 ∧ lvl d b = 1 ∧
    (∀ j ≤ b, 0 ≤ lvl d j ∧ lvl d j ≤ 1) ∧
    (∀ i j, i ≤ j → j ≤ b → lvl d i ≤ lvl d j) ∧
    ∀ j < b, lvl d j + D ≤ lvl d (j+1)

theorem levels : levels_stmt := by
  intro b D d hD hd
  have mono : ∀ i j, i ≤ j → j ≤ b → lvl d i ≤ lvl d j := by
    intro i j hij hj
    exact sum_le_sum_of_subset_of_nonneg (range_mono hij)
      (fun a ha _ => hD.trans (hd.2 a (range_mono hj ha)))
  have start : lvl d 0 = 0 := by simp [lvl]
  have finish : lvl d b = 1 := hd.1
  refine ⟨start, finish, ?_, mono, ?_⟩
  · intro j hj
    exact ⟨start.symm.le.trans (mono 0 j (Nat.zero_le _) hj),
      (mono j b hj le_rfl).trans finish.le⟩
  · intro j hj
    unfold lvl
    rw [sum_range_succ]
    linarith only [hd.2 j (mem_range.mpr hj)]

def reflect_stmt : Prop :=
  ∀ b, Set.InjOn (backwards b) (range b : Set ℕ) ∧ ∀ j < b,
    earlier (range b) id j = range j ∧
    earlier (range b) (backwards b) j = range b \ range (j+1)

theorem reflect : reflect_stmt := by
  intro b
  constructor
  · intro i hi j hj h
    have il : i < b := mem_range.mp hi
    have jl : j < b := mem_range.mp hj
    unfold backwards at h
    omega
  · intro j hj
    constructor
    · ext i
      simp only [earlier, id_eq, mem_filter, mem_range]
      omega
    · ext i
      simp only [earlier, backwards, mem_filter, mem_sdiff, mem_range]
      omega

def left_request_stmt : Prop :=
  ∀ (b i : ℕ) (q : Weights) (s : Index) (d : Weights), 0 < s i → s i ≤ b →
    Request (range b) q id (fun j => s j - 1) i d →
    q i * lvl d (s i - 1) + (1 - q i) ≤ lvl d (s i)

theorem left_request : left_request_stmt := by
  intro b i q s d h0 hb h
  have j : s i - 1 < b := by omega
  change (1 - q i) * (1 - ∑ r ∈ earlier (range b) id (s i - 1), d r) ≤ d (s i - 1) at h
  rw [((reflect b).2 _ j).1] at h
  have e : lvl d (s i - 1) + d (s i - 1) = lvl d (s i) := by
    unfold lvl
    rw [← sum_range_succ, Nat.sub_add_cancel h0]
  change (1 - q i) * (1 - lvl d (s i - 1)) ≤ d (s i - 1) at h
  linarith only [e,h]

def right_request_stmt : Prop :=
  ∀ (b i : ℕ) (q : Weights) (s : Index) (d : Weights), s i < b → lvl d b = 1 →
    Request (range b) q (backwards b) s i d →
    lvl d (s i) ≤ q i * lvl d (s i + 1)

theorem right_request : right_request_stmt := by
  intro b i q s d hb htotal h
  unfold Request at h
  rw [((reflect b).2 _ hb).2] at h
  have sub : range (s i + 1) ⊆ range b := range_mono hb
  have c : (∑ j ∈ range b \ range (s i + 1), d j) + lvl d (s i + 1) = 1 :=
    (sum_sdiff sub).trans htotal
  have e : lvl d (s i + 1) = lvl d (s i) + d (s i) := sum_range_succ _ _
  have t : 1 - (∑ j ∈ range b \ range (s i + 1), d j) = lvl d (s i + 1) := by
    linarith only [c]
  rw [t] at h
  linarith only [e,h]

structure Row where
  edges : Keys
  dest : Index
  atLevel : ℕ
  low : ℕ
  high : ℕ
  cheapest : ℕ
  floor : Weights

def Row.total (r : Row) := ∑ e ∈ r.edges, r.floor e
def Row.q (r : Row) := 1 - r.total + r.floor r.cheapest

structure Valid (b : ℕ) (r : Row) : Prop where
  low_mem : r.low ∈ r.edges
  high_mem : r.high ∈ r.edges
  cheap_mem : r.cheapest ∈ r.edges
  min_floor : ∀ e ∈ r.edges, r.floor r.cheapest ≤ r.floor e
  pos : ∀ e ∈ r.edges, 0 < r.floor e
  budget : r.total ≤ 1
  bounded : ∀ e ∈ r.edges, r.dest e ≤ b
  below : r.dest r.low < r.atLevel
  above : r.atLevel < r.dest r.high

def Legal (r : Row) (p : Weights) :=
  (∑ e ∈ r.edges, p e) = 1 ∧ ∀ e ∈ r.edges, r.floor e ≤ p e

def mean (r : Row) (p d : Weights) :=
  ∑ e ∈ r.edges, p e * lvl d (r.dest e)

def tilt (r : Row) (j : ℕ) : Weights :=
  fun e => r.floor e + if j = e then 1 - r.total else 0

def row_bounds_stmt : Prop :=
  ∀ (b : ℕ) (r : Row), Valid b r →
    (0 < r.q ∧ r.q ≤ 1) ∧ 0 < r.atLevel ∧ r.atLevel < b

theorem row_bounds : row_bounds_stmt := by
  intro b r hv
  have small : r.floor r.cheapest ≤ r.total :=
    single_le_sum (fun j hj => (hv.pos j hj).le) hv.cheap_mem
  have hl := hv.below
  have hu := hv.above
  have e := hv.bounded r.high hv.high_mem
  have hp := hv.pos _ hv.cheap_mem
  have hb := hv.budget
  unfold Row.q
  exact ⟨⟨by linarith, by linarith⟩, by omega, by omega⟩

def tilt_legal_stmt : Prop :=
  ∀ (b : ℕ) (r : Row), Valid b r → ∀ j ∈ r.edges,
    Legal r (tilt r j) ∧ r.q ≤ tilt r j j

theorem tilt_legal : tilt_legal_stmt := by
  intro b r hv j hj
  have coeff : 0 ≤ 1 - r.total := sub_nonneg.mpr hv.budget
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold tilt
    rw [sum_add_distrib]
    simp only [sum_ite_eq, if_pos hj]
    unfold Row.total
    ring
  · intro e _
    apply le_add_of_nonneg_right
    split
    · exact coeff
    · exact le_rfl
  · simp only [Row.q, tilt, if_true]
    linarith only [hv.min_floor j hj]

def mean_tilt_stmt : Prop :=
  ∀ (r : Row) (j : ℕ) (d : Weights), j ∈ r.edges →
    mean r (tilt r j) d = mean r r.floor d + (1 - r.total) * lvl d (r.dest j)

theorem mean_tilt : mean_tilt_stmt := by
  intro r j d hj
  unfold mean tilt
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, if_pos hj]

def blend_mean_stmt : Prop :=
  ∀ (r : Row) (p : Weights), LinearScore (mean r p)

theorem blend_mean : blend_mean_stmt := by
  intro r p x y a
  unfold mean
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  have e : lvl (blend x y a) (r.dest j) =
      (1-a)*lvl x (r.dest j) + a*lvl y (r.dest j) := blend_sum _ _ _ _
  rw [e]
  ring

def normalize_mean_stmt : Prop :=
  ∀ (r : Row) (d x y : Weights) (a : ℝ), Legal r x → Legal r y → 0 ≤ a → a ≤ 1 →
    Legal r (blend x y a) ∧
      mean r (blend x y a) d = (1-a)*mean r x d + a*mean r y d

theorem normalize_mean : normalize_mean_stmt := by
  intro r d x y a hx hy h0 h1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · dsimp only [blend]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx.1, hy.1]
    ring
  · intro j hj
    unfold blend
    have lx := mul_le_mul_of_nonneg_left (hx.2 j hj) (sub_nonneg.mpr h1)
    have ly := mul_le_mul_of_nonneg_left (hy.2 j hj) h0
    linarith only [lx,ly]
  · unfold mean
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro j _
    unfold blend
    ring

def deficit (r : Row) (d : Weights) :=
  mean r (tilt r r.low) d - lvl d r.atLevel

def excess (r : Row) (d : Weights) :=
  lvl d r.atLevel - mean r (tilt r r.high) d

def compatible_rows_stmt : Prop :=
  ∀ (b : ℕ) (s : Keys) (D : ℝ) (rows : ℕ → Row), 0 ≤ D →
    (∀ i ∈ s, Valid b (rows i)) →
    Compatible (range b) s D (fun i => deficit (rows i)) (fun i => excess (rows i))

theorem compatible_rows : compatible_rows_stmt := by
  intro b s D rows hD hv i hi
  let r := rows i
  have h : Valid b r := hv i hi
  change LinearScore (deficit r) ∧ LinearScore (excess r) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro x y a
    unfold deficit
    have e : lvl (blend x y a) r.atLevel =
        (1-a)*lvl x r.atLevel + a*lvl y r.atLevel := blend_sum _ _ _ _
    rw [blend_mean r (tilt r r.low) x y a, e]
    ring
  · intro x y a
    unfold excess
    have e : lvl (blend x y a) r.atLevel =
        (1-a)*lvl x r.atLevel + a*lvl y r.atLevel := blend_sum _ _ _ _
    rw [blend_mean r (tilt r r.high) x y a, e]
    ring
  · intro d hd
    change deficit r d + excess r d ≤ 0
    unfold deficit excess
    rw [mean_tilt r r.low d h.low_mem, mean_tilt r r.high d h.high_mem]
    have rel := (levels b D d hD hd).2.2.2.1 (r.dest r.low) (r.dest r.high)
      (h.below.trans h.above).le (h.bounded _ h.high_mem)
    linarith only [mul_le_mul_of_nonneg_left rel (sub_nonneg.mpr h.budget)]

def mean_limits_stmt : Prop :=
  ∀ (b : ℕ) (D : ℝ) (r : Row) (d : Weights), 0 ≤ D → Valid b r →
    Simplex (range b) D d →
    mean r (tilt r r.low) d ≤ r.q * lvl d (r.atLevel - 1) + (1-r.q) ∧
    r.q * lvl d (r.atLevel+1) ≤ mean r (tilt r r.high) d

theorem mean_limits : mean_limits_stmt := by
  intro b D r d hD hv hd
  have hs := levels b D d hD hd
  have hp := (row_bounds b r hv).1.1
  have hx := (row_bounds b r hv).2.2
  have low := tilt_legal b r hv r.low hv.low_mem
  have high := tilt_legal b r hv r.high hv.high_mem
  have inside : ∀ e ∈ r.edges, 0 ≤ lvl d (r.dest e) ∧ lvl d (r.dest e) ≤ 1 :=
    fun e he => hs.2.2.1 _ (hv.bounded _ he)
  constructor
  · let p := tilt r r.low
    have pos : ∀ e ∈ r.edges, 0 ≤ p e :=
      fun e he => (hv.pos e he).le.trans (low.1.2 e he)
    have ub : ∀ e ∈ r.edges, 0 ≤ p e * (1 - lvl d (r.dest e)) :=
      fun e he => mul_nonneg (pos e he) (sub_nonneg.mpr (inside e he).2)
    have one := single_le_sum ub hv.low_mem
    simp only [mul_sub, mul_one, sum_sub_distrib] at one
    have sm : (∑ e ∈ r.edges, p e) = 1 := low.1.1
    rw [sm] at one
    have s1 := mul_le_mul_of_nonneg_right low.2
      (sub_nonneg.mpr (inside _ hv.low_mem).2)
    have bound := hv.below
    have s2 := mul_le_mul_of_nonneg_left
      (hs.2.2.2.1 (r.dest r.low) (r.atLevel - 1) (by omega) (by omega)) hp.le
    change (∑ e ∈ r.edges, p e * lvl d (r.dest e)) ≤ _
    change r.q * (1 - lvl d (r.dest r.low)) ≤ p r.low * _ at s1
    linarith only [one, s1, s2]
  · let p := tilt r r.high
    have pos : ∀ e ∈ r.edges, 0 ≤ p e :=
      fun e he => (hv.pos e he).le.trans (high.1.2 e he)
    have one : p r.high * lvl d (r.dest r.high) ≤ mean r p d :=
      single_le_sum (fun e he => mul_nonneg (pos e he) (inside e he).1) hv.high_mem
    have s1 := mul_le_mul_of_nonneg_right high.2 (inside _ hv.high_mem).1
    have s2 := mul_le_mul_of_nonneg_left
      (hs.2.2.2.1 (r.atLevel+1) (r.dest r.high) hv.above (hv.bounded _ hv.high_mem)) hp.le
    exact s2.trans (s1.trans one)

def realize_stmt : Prop :=
  ∀ (b : ℕ) (r : Row) (d : Weights), Valid b r → deficit r d ≤ 0 → excess r d ≤ 0 →
    ∃ p, Legal r p ∧ mean r p d = lvl d r.atLevel

theorem realize : realize_stmt := by
  intro b r d hv low high
  let l := tilt r r.low
  let h := tilt r r.high
  have hl : Legal r l := (tilt_legal b r hv _ hv.low_mem).1
  have hh : Legal r h := (tilt_legal b r hv _ hv.high_mem).1
  have a : mean r l d ≤ lvl d r.atLevel := sub_nonpos.mp low
  have c : lvl d r.atLevel ≤ mean r h d := sub_nonpos.mp high
  rcases a.eq_or_lt with e | lt
  · exact ⟨l,hl,e⟩
  let t := (lvl d r.atLevel - mean r l d) / (mean r h d - mean r l d)
  have larger : 0 < mean r h d - mean r l d := sub_pos.mpr (lt.trans_le c)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr a) larger.le
  have hu : t ≤ 1 := (div_le_iff₀ larger).mpr (by linarith only [c])
  obtain ⟨ok,e⟩ := normalize_mean r d l h t hl hh ht hu
  refine ⟨blend l h t, ok, ?_⟩
  rw [e]
  unfold t
  field_simp
  ring

def qValues (rows : ℕ → Row) : Weights := fun i => (rows i).q
def nodes (rows : ℕ → Row) : Index := fun i => (rows i).atLevel

def placed_stmt : Prop :=
  ∀ (b : ℕ) (s : Keys) (D : ℝ) (rows : ℕ → Row), 0 < b → 0 ≤ D →
    (∀ i ∈ s, Valid b (rows i)) → Budget (range b) s (qValues rows) D →
    Achieve (range b) s s D (fun i => deficit (rows i)) (fun i => excess (rows i))

theorem placed : placed_stmt := by
  intro b s D rows hb hD hv hbudget
  apply merge_all (range b) s D _ _ (compatible_rows b s D rows hD hv)
  intro l hl h hh dis
  let q := qValues rows
  let t := nodes rows
  let a : Index := fun j => t j - 1
  have bounds (i : ℕ) (hi : i ∈ s) : 0 < t i ∧ t i < b :=
    (row_bounds b _ (hv i hi)).2
  have qa : UnitWeights q s := fun i hi =>
    ⟨(row_bounds b _ (hv i hi)).1.1.le, (row_bounds b _ (hv i hi)).1.2⟩
  have la : ∀ i ∈ l, a i ∈ range b := by
    intro i hi
    have e := bounds i (hl hi)
    unfold a
    exact mem_range.mpr (by omega)
  have ra : ∀ i ∈ h, t i ∈ range b :=
    fun i hi => mem_range.mpr (bounds i (hh hi)).2
  have inj : Set.InjOn id (range b : Set ℕ) := fun _ _ _ _ e => e
  obtain ⟨d, hd, lower, upper⟩ :=
    selected (range b) s l h q id (backwards b) a t D ⟨0, mem_range.mpr hb⟩
      hD hbudget qa inj (reflect b).1 hl hh dis la ra
  refine ⟨d, hd, ?_, ?_⟩
  · intro i hi
    obtain ⟨hp,hb'⟩ := bounds i (hl hi)
    have e := left_request b i q t d hp hb'.le (lower i hi)
    exact sub_nonpos.mpr ((mean_limits b D _ d hD (hv i (hl hi)) hd).1.trans e)
  · intro i hi
    have e := right_request b i q t d (bounds i (hh hi)).2 hd.1 (upper i hi)
    exact sub_nonpos.mpr (e.trans (mean_limits b D _ d hD (hv i (hh hi)) hd).2)

def Spaced (b : ℕ) (s : Keys) (D : ℝ) (rows : ℕ → Row) :=
  ∃ (d : Weights) (laws : ℕ → Weights), Simplex (range b) D d ∧
    lvl d 0 = 0 ∧ lvl d b = 1 ∧ (∀ j < b, lvl d j + D ≤ lvl d (j+1)) ∧
    ∀ i ∈ s, Legal (rows i) (laws i) ∧ mean (rows i) (laws i) d = lvl d (rows i).atLevel

/-- The simultaneous floor bound for all finite systems of mixing rows.
The levels and probabilities are conclusions, including when some rows
must share the same level or have zero probability slack. -/
def simultaneous_spacing_stmt : Prop :=
  ∀ (b : ℕ) (s : Keys) (D : ℝ) (rows : ℕ → Row), 0 < b → 0 < D →
    (∀ i ∈ s, Valid b (rows i)) → Budget (range b) s (qValues rows) D →
    Spaced b s D rows

theorem simultaneous_spacing : simultaneous_spacing_stmt := by
  intro b s D rows hb hd hv hbudget
  obtain ⟨d, ok, low, high⟩ := placed b s D rows hb hd.le hv hbudget
  have all : ∀ i, ∃ p, i ∈ s → Legal (rows i) p ∧
      mean (rows i) p d = lvl d (rows i).atLevel := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨p, hp⟩ := realize b _ d (hv i hi) (low i hi) (high i hi)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨fun _ => 0, fun h => False.elim (hi h)⟩
  choose f hf using all
  have lv := levels b D d hd.le ok
  exact ⟨d, f, ok, lv.1, lv.2.1, lv.2.2.2.2, hf⟩

/-- A finite row index has position equal to the number of smaller indices. -/
def rankIn (s : Keys) (i : ℕ) := (s.filter (fun j => j < i)).card

def rank_lt_stmt : Prop :=
  ∀ (s : Keys) (i : ℕ), i ∈ s → rankIn s i < s.card

theorem rank_lt : rank_lt_stmt := by
  intro s i hi
  refine card_lt_card ⟨filter_subset _ _, ?_⟩
  intro h
  exact (lt_irrefl i) (mem_filter.mp (h hi)).2

def chain_bound_stmt : Prop :=
  ∀ (s : Keys) (v q : Weights), v 0 ≤ 1 → (∀ i ∈ s, 0 ≤ q i) →
    (∀ i ∈ s, v (rankIn s i + 1) ≤ q i * v (rankIn s i)) →
    v s.card ≤ ∏ i ∈ s, q i

theorem chain_bound : chain_bound_stmt := by
  intro s v q h0
  induction s using Finset.induction_on_max with
  | h0 =>
    intro _ _
    simpa using h0
  | step a t hlt ih =>
    intro hn hs
    have ha : a ∉ t := fun h => lt_irrefl _ (hlt a h)
    have old (i : ℕ) (hi : i ∈ t) : rankIn (insert a t) i = rankIn t i := by
      have e : (insert a t).filter (fun j => j < i) = t.filter (fun j => j < i) := by
        rw [filter_insert]
        exact if_neg (not_lt.mpr (hlt i hi).le)
      unfold rankIn
      rw [e]
    have last : rankIn (insert a t) a = t.card := by
      unfold rankIn
      rw [filter_insert, if_neg (lt_irrefl a), filter_true_of_mem hlt]
    have prev : v t.card ≤ ∏ i ∈ t, q i := by
      refine ih (fun i hi => hn i (mem_insert_of_mem hi)) ?_
      intro i hi
      have h := hs i (mem_insert_of_mem hi)
      rw [old i hi] at h
      exact h
    have h := hs a (mem_insert_self _ _)
    rw [last] at h
    rw [card_insert_of_notMem ha, prod_insert ha]
    exact h.trans (mul_le_mul_of_nonneg_left prev (hn a (mem_insert_self _ _)))

def cumulative_gap_stmt : Prop :=
  ∀ (b : ℕ) (D : ℝ) (d : Weights), Simplex (range b) D d →
    ∀ i j, i ≤ j → j ≤ b → lvl d i + ((j : ℝ) - i)*D ≤ lvl d j

theorem cumulative_gap : cumulative_gap_stmt := by
  intro b D d hd i j hij hjb
  have mono : range i ⊆ range j := range_mono hij
  have lower : (∑ _ ∈ range j \ range i, D) ≤ ∑ k ∈ range j \ range i, d k :=
    sum_le_sum fun k hk => hd.2 k (range_mono hjb (mem_sdiff.mp hk).1)
  rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset mono, card_range, card_range,
    Nat.cast_sub hij] at lower
  have hs : (∑ k ∈ range j \ range i, d k) + lvl d i = lvl d j := sum_sdiff mono
  linarith only [lower,hs]

/-- An edge distinct from the cheapest one always exists in a mixing row. -/
def other (r : Row) := if r.low = r.cheapest then r.high else r.low

def other_edge_stmt : Prop :=
  ∀ (b : ℕ) (r : Row), Valid b r → other r ∈ r.edges ∧ other r ≠ r.cheapest

theorem other_edge : other_edge_stmt := by
  intro b r h
  unfold other
  split
  · rename_i e
    refine ⟨h.high_mem, ?_⟩
    intro f
    have diff : r.low ≠ r.high := fun z =>
      (ne_of_lt (h.below.trans h.above)) (congrArg r.dest z)
    exact diff (e.trans f.symm)
  · exact ⟨h.low_mem, ‹r.low ≠ r.cheapest›⟩

/-- Reuse all edge floors and send the cheapest edge to the preceding
level of the ladder. All other edges go to the opposite endpoint. -/
def wire (r : Row) (center prev fixed lo hi : ℕ) : Row :=
  { r with atLevel := center
           dest := fun e => if e = r.cheapest then prev else fixed
           low := lo
           high := hi }

def up (b j : ℕ) (r : Row) := wire r (j+1) j b r.cheapest (other r)
def down (b j : ℕ) (r : Row) := wire r (b-(j+1)) (b-j) 0 (other r) r.cheapest

def valid_wires_stmt : Prop :=
  ∀ (b j : ℕ) (r : Row), Valid b r → j+1 < b →
    Valid b (up b j r) ∧ Valid b (down b j r)

theorem valid_wires : valid_wires_stmt := by
  intro b j r h hj
  obtain ⟨ho, hne⟩ := other_edge b r h
  constructor
  · refine ⟨h.cheap_mem, ho, h.cheap_mem, h.min_floor, h.pos, h.budget, ?_, ?_, ?_⟩
    · intro e _
      simp only [up, wire]
      split <;> omega
    · simp [up, wire]
    · simpa only [up, wire, if_neg hne] using hj
  · refine ⟨ho, h.cheap_mem, h.cheap_mem, h.min_floor, h.pos, h.budget, ?_, ?_, ?_⟩
    · intro e _
      simp only [down, wire]
      split <;> omega
    · simp only [down, wire, if_neg hne]
      omega
    · simp only [down, wire, if_true]
      omega

def cheap_limit_stmt : Prop :=
  ∀ (b : ℕ) (r : Row) (p : Weights), Valid b r → Legal r p → p r.cheapest ≤ r.q

theorem cheap_limit : cheap_limit_stmt := by
  intro b r p hv hp
  have bound : (∑ e ∈ r.edges.erase r.cheapest, r.floor e) ≤
      ∑ e ∈ r.edges.erase r.cheapest, p e :=
    sum_le_sum fun e he => hp.2 e (mem_of_mem_erase he)
  have a := sum_erase_add _ r.floor hv.cheap_mem
  have c := sum_erase_add _ p hv.cheap_mem
  unfold Row.q Row.total
  linarith only [a,c,bound,hp.1]

def wire_value_stmt : Prop :=
  ∀ (b : ℕ) (r : Row) (p d : Weights) (c j k l h : ℕ),
    Valid b r → Legal r p →
    mean (wire r c j k l h) p d =
      lvl d k + p r.cheapest * (lvl d j - lvl d k)

theorem wire_value : wire_value_stmt := by
  intro b r p d c j k l h hv hp
  calc
    mean (wire r c j k l h) p d =
        ∑ e ∈ r.edges, (p e * lvl d k +
          if r.cheapest = e then p e * (lvl d j - lvl d k) else 0) := by
      refine sum_congr rfl ?_
      intro e _
      by_cases he : e = r.cheapest
      · subst e
        simp only [wire, if_true]
        ring
      · simp [wire, he, Ne.symm he]
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, hp.1, one_mul, sum_ite_eq, if_pos hv.cheap_mem]

def wires_contract_stmt : Prop :=
  ∀ (b j : ℕ) (D : ℝ) (r : Row) (p d : Weights), 0 ≤ D → Valid b r →
    j+1 < b → Simplex (range b) D d → Legal r p →
    1 - mean (up b j r) p d ≤ r.q * (1 - lvl d j) ∧
    mean (down b j r) p d ≤ r.q * lvl d (b-j)

theorem wires_contract : wires_contract_stmt := by
  intro b j D r p d hD hv hj hd hp
  have capped := cheap_limit b r p hv hp
  have lv := levels b D d hD hd
  constructor
  · unfold up
    rw [wire_value b r p d _ _ _ _ _ hv hp, lv.2.1]
    have h := mul_le_mul_of_nonneg_right capped (sub_nonneg.mpr (lv.2.2.1 j (by omega)).2)
    linarith only [h]
  · unfold down
    rw [wire_value b r p d _ _ _ _ _ hv hp, lv.1, zero_add, sub_zero]
    exact mul_le_mul_of_nonneg_right capped (lv.2.2.1 (b-j) (by omega)).1

def ladders (b : ℕ) (u v : Keys) (rows : ℕ → Row) (i : ℕ) :=
  if i ∈ u then up b (rankIn u i) (rows i)
  else if i ∈ v then down b (rankIn v i) (rows i)
  else rows i

def SameFloors (s : Keys) (rows rows' : ℕ → Row) :=
  ∀ i ∈ s, (rows' i).edges = (rows i).edges ∧
    (rows' i).floor = (rows i).floor ∧ (rows' i).cheapest = (rows i).cheapest

def Robust (b : ℕ) (s : Keys) (D : ℝ) (rows : ℕ → Row) : Prop :=
  ∀ rows', SameFloors s rows rows' → (∀ i ∈ s, Valid b (rows' i)) → Spaced b s D rows'

def ladders_valid_stmt : Prop :=
  ∀ (b : ℕ) (s u v : Keys) (rows : ℕ → Row), s.card < b → u ⊆ s → v ⊆ s →
    (∀ i ∈ s, Valid b (rows i)) →
    SameFloors s rows (ladders b u v rows) ∧ ∀ i ∈ s, Valid b (ladders b u v rows i)

theorem ladders_valid : ladders_valid_stmt := by
  intro b s u v rows hb hu hv h
  constructor
  · intro i _
    unfold ladders
    split
    · exact ⟨rfl,rfl,rfl⟩
    · split <;> exact ⟨rfl,rfl,rfl⟩
  · intro i hi
    unfold ladders
    split
    · rename_i hj
      have hiu := (rank_lt u i hj).trans_le (card_le_card hu)
      exact (valid_wires b (rankIn u i) (rows i) (h i hi) (by omega)).1
    · split
      · rename_i hj
        have hiv := (rank_lt v i hj).trans_le (card_le_card hv)
        exact (valid_wires b (rankIn v i) (rows i) (h i hi) (by omega)).2
      · exact h i hi

def sharp_bound_stmt : Prop :=
  ∀ (b : ℕ) (s u v : Keys) (D : ℝ) (rows : ℕ → Row),
    s.card < b → u ⊆ s → v ⊆ s → Disjoint u v → 0 ≤ D →
    (∀ i ∈ s, Valid b (rows i)) → Spaced b s D (ladders b u v rows) →
    1 + ((b : ℝ) - u.card - v.card) * D ≤
      (∏ i ∈ u, qValues rows i) + (∏ i ∈ v, qValues rows i)

theorem sharp_bound : sharp_bound_stmt := by
  intro b s u v D rows hb hu hv dis hD h spaced
  obtain ⟨d, laws, hd, start, finish, _, hrow⟩ := spaced
  have bound : u.card + v.card ≤ s.card := by
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset hu hv)
  have left : 1 - lvl d u.card ≤ ∏ i ∈ u, qValues rows i := by
    refine chain_bound u (fun j => 1 - lvl d j) (qValues rows) (by norm_num [start])
      (fun i hi => (row_bounds b _ (h i (hu hi))).1.1.le) ?_
    intro i hi
    have localRow := hrow i (hu hi)
    rw [ladders, if_pos hi] at localRow
    have ord := rank_lt u i hi
    have m := (wires_contract b (rankIn u i) D (rows i) (laws i) d hD (h i (hu hi))
      (by omega) hd localRow.1).1
    rw [localRow.2] at m
    exact m
  have right : lvl d (b - v.card) ≤ ∏ i ∈ v, qValues rows i := by
    refine chain_bound v (fun j => lvl d (b - j)) (qValues rows) (by simpa using finish.le)
      (fun i hi => (row_bounds b _ (h i (hv hi))).1.1.le) ?_
    intro i hi
    have localRow := hrow i (hv hi)
    have outside : i ∉ u := fun hiu => disjoint_left.mp dis hiu hi
    rw [ladders, if_neg outside, if_pos hi] at localRow
    have ord := rank_lt v i hi
    have m := (wires_contract b (rankIn v i) D (rows i) (laws i) d hD (h i (hv hi))
      (by omega) hd localRow.1).2
    rw [localRow.2] at m
    exact m
  have gap := cumulative_gap b D d hd u.card (b - v.card) (by omega) (by omega)
  rw [Nat.cast_sub (show v.card ≤ b by omega)] at gap
  linarith only [left,right,gap]

/-- Exact minimax spacing for a fixed family of row floors and a full
set of possible gaps. The quantifier includes every admissible choice
of mixing centers and edge destinations, even several at one center. -/
def robust_iff_stmt : Prop :=
  ∀ (s : Keys) (D : ℝ) (rows : ℕ → Row), 0 < D →
    (∀ i ∈ s, Valid (s.card+1) (rows i)) →
    (Robust (s.card+1) s D rows ↔ Budget (range (s.card+1)) s (qValues rows) D)

theorem robust_iff : robust_iff_stmt := by
  intro s D rows hD hv
  constructor
  · intro h u hu v hv' dis
    obtain ⟨same, valid⟩ := ladders_valid (s.card+1) s u v rows (by omega) hu hv' hv
    rw [card_range]
    exact sharp_bound (s.card+1) s u v D rows (by omega) hu hv' dis hD.le hv
      (h _ same valid)
  · intro bound rows' same valid
    apply simultaneous_spacing (s.card+1) s D rows' (by omega) hD valid
    intro u hu v hv' dis
    have weights : ∀ i ∈ s, qValues rows' i = qValues rows i := by
      intro i hi
      obtain ⟨edges, floor, cheap⟩ := same i hi
      simp only [qValues, Row.q, Row.total, edges, floor, cheap]
    rw [prod_congr (s₂ := u) rfl (fun i hi => weights i (hu hi)),
        prod_congr (s₂ := v) rfl (fun i hi => weights i (hv' hi))]
    exact bound u hu v hv' dis

def threshold (q : ℝ) (k : ℕ) := q^(k/2) + q^((k+1)/2)

def balance_stmt : Prop :=
  ∀ (q : ℝ) (a b : ℕ), 0 ≤ q → q ≤ 1 → threshold q (a+b) ≤ q^a + q^b

theorem balance : balance_stmt := by
  intro q a b h0 h1
  have aux : ∀ t j : ℕ, threshold q (j+(j+t)) ≤ q^j + q^(j+t) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro j
      match t with
      | 0 =>
        unfold threshold
        rw [show (j + (j+0))/2 = j by omega, show (j+(j+0)+1)/2 = j by omega]
        simp
      | 1 =>
        unfold threshold
        rw [show (j + (j+1))/2 = j by omega, show (j+(j+1)+1)/2 = j+1 by omega]
      | d+2 =>
        have h := ih d (by omega) (j+1)
        rw [show j+1+(j+1+d) = j+(j+(d+2)) by omega,
            show j+1+d = j+d+1 by omega] at h
        apply h.trans
        have pow : q^(j+d+1) ≤ q^j := pow_le_pow_of_le_one h0 h1 (by omega)
        have comp := mul_le_mul_of_nonneg_right pow (sub_nonneg.mpr h1)
        rw [show j+(d+2) = (j+d+1)+1 by omega, pow_succ q (j+d+1), pow_succ q j]
        linarith only [comp]
  rcases le_total a b with hab | hba
  · have h := aux (b-a) a
    rwa [show a + (b-a) = b by omega] at h
  · have h := aux (a-b) b
    rwa [show b + (a-b) = a by omega, Nat.add_comm b a, add_comm (q^b) (q^a)] at h

def threshold_bound_stmt : Prop :=
  ∀ (q : ℝ) (k a b : ℕ), 0 ≤ q → q ≤ 1 → a+b ≤ k → threshold q k ≤ q^a + q^b

theorem threshold_bound : threshold_bound_stmt := by
  intro q k a b h0 h1 h
  have hb := balance q (k-b) b h0 h1
  rw [Nat.sub_add_cancel (show b ≤ k by omega)] at hb
  have e : q^(k-b) ≤ q^a := pow_le_pow_of_le_one h0 h1 (by omega)
  linarith only [hb,e]

def common_budget_stmt : Prop :=
  ∀ (s : Keys) (q : ℝ) (p : Weights), 0 ≤ q → q ≤ 1 → (∀ i ∈ s, p i = q) →
    ((∃ D : ℝ, 0 < D ∧ Budget (range (s.card+1)) s p D) ↔ 1 < threshold q s.card)

theorem common_budget : common_budget_stmt := by
  intro s q p h0 h1 he
  constructor
  · rintro ⟨D,hD,hb⟩
    obtain ⟨u,hu,eu⟩ := exists_subset_card_eq (show s.card/2 ≤ s.card by omega)
    let v := s \ u
    have hv : v ⊆ s := sdiff_subset
    have dis : Disjoint u v := disjoint_sdiff
    have ev : v.card = (s.card+1)/2 := by
      unfold v
      rw [card_sdiff_of_subset hu, eu]
      omega
    have bound := hb u hu v hv dis
    have c : u.card + v.card = s.card := by omega
    have cc : (u.card : ℝ) + v.card = s.card := by exact_mod_cast c
    rw [card_range, Nat.cast_add, Nat.cast_one,
      show (s.card : ℝ)+1-u.card-v.card = 1 by linarith only [cc],
      prod_eq_pow_card (fun i hi => he i (hu hi)),
      prod_eq_pow_card (fun i hi => he i (hv hi)), eu, ev] at bound
    unfold threshold
    linarith only [hD,bound]
  · intro ht
    let D := (threshold q s.card - 1) / ((s.card : ℝ) + 1)
    have positive : 0 < (s.card : ℝ) + 1 := by positivity
    have hp : 0 < D := div_pos (sub_pos.mpr ht) positive
    have total : 1 + ((s.card : ℝ) + 1) * D = threshold q s.card := by
      unfold D
      field_simp
      ring
    refine ⟨D,hp,?_⟩
    intro u hu v hv dis
    have count : u.card + v.card ≤ s.card := by
      rw [← card_union_of_disjoint dis]
      exact card_le_card (union_subset hu hv)
    have cu : 0 ≤ (u.card : ℝ)*D := by positivity
    have cv : 0 ≤ (v.card : ℝ)*D := by positivity
    rw [card_range, Nat.cast_add, Nat.cast_one,
      prod_eq_pow_card (fun i hi => he i (hu hi)),
      prod_eq_pow_card (fun i hi => he i (hv hi))]
    linarith only [cu,cv,total,threshold_bound q s.card u.card v.card h0 h1 count]

/-- In particular a binary row with two identical floors η has q = 1 - η. -/
def common_threshold_stmt : Prop :=
  ∀ (s : Keys) (rows : ℕ → Row) (q : ℝ), 0 ≤ q → q ≤ 1 →
    (∀ i ∈ s, Valid (s.card+1) (rows i)) → (∀ i ∈ s, (rows i).q = q) →
    ((∃ D : ℝ, 0 < D ∧ Robust (s.card+1) s D rows) ↔
      1 < q^(s.card/2) + q^((s.card+1)/2))

theorem common_threshold : common_threshold_stmt := by
  intro s rows q h0 h1 hv he
  have bound := common_budget s q (qValues rows) h0 h1 he
  constructor
  · rintro ⟨D,hD,ok⟩
    exact bound.mp ⟨D,hD,(robust_iff s D rows hD hv).mp ok⟩
  · intro h
    obtain ⟨D,hD,ok⟩ := bound.mpr h
    exact ⟨D,hD,(robust_iff s D rows hD hv).mpr ok⟩

end

end OrderFloors

-- Public statement comparisons and dependency reports.
example : OrderFloors.telescope_stmt := OrderFloors.telescope
#print axioms OrderFloors.telescope
example : OrderFloors.mass_nonneg_stmt := OrderFloors.mass_nonneg
#print axioms OrderFloors.mass_nonneg
example : OrderFloors.subset_mass_stmt := OrderFloors.subset_mass
#print axioms OrderFloors.subset_mass
example : OrderFloors.consumed_stmt := OrderFloors.consumed
#print axioms OrderFloors.consumed
example : OrderFloors.select_rows_stmt := OrderFloors.select_rows
#print axioms OrderFloors.select_rows
example : OrderFloors.allocate_stmt := OrderFloors.allocate
#print axioms OrderFloors.allocate
example : OrderFloors.sum_envelope_stmt := OrderFloors.sum_envelope
#print axioms OrderFloors.sum_envelope
example : OrderFloors.envelope_bound_stmt := OrderFloors.envelope_bound
#print axioms OrderFloors.envelope_bound
example : OrderFloors.fill_stmt := OrderFloors.fill
#print axioms OrderFloors.fill
example : OrderFloors.selected_stmt := OrderFloors.selected
#print axioms OrderFloors.selected
example : OrderFloors.blend_sum_stmt := OrderFloors.blend_sum
#print axioms OrderFloors.blend_sum
example : OrderFloors.blend_simplex_stmt := OrderFloors.blend_simplex
#print axioms OrderFloors.blend_simplex
example : OrderFloors.preserve_stmt := OrderFloors.preserve
#print axioms OrderFloors.preserve
example : OrderFloors.crossing_stmt := OrderFloors.crossing
#print axioms OrderFloors.crossing
example : OrderFloors.merge_one_stmt := OrderFloors.merge_one
#print axioms OrderFloors.merge_one
example : OrderFloors.merge_all_stmt := OrderFloors.merge_all
#print axioms OrderFloors.merge_all
example : OrderFloors.levels_stmt := OrderFloors.levels
#print axioms OrderFloors.levels
example : OrderFloors.reflect_stmt := OrderFloors.reflect
#print axioms OrderFloors.reflect
example : OrderFloors.left_request_stmt := OrderFloors.left_request
#print axioms OrderFloors.left_request
example : OrderFloors.right_request_stmt := OrderFloors.right_request
#print axioms OrderFloors.right_request
example : OrderFloors.row_bounds_stmt := OrderFloors.row_bounds
#print axioms OrderFloors.row_bounds
example : OrderFloors.tilt_legal_stmt := OrderFloors.tilt_legal
#print axioms OrderFloors.tilt_legal
example : OrderFloors.mean_tilt_stmt := OrderFloors.mean_tilt
#print axioms OrderFloors.mean_tilt
example : OrderFloors.blend_mean_stmt := OrderFloors.blend_mean
#print axioms OrderFloors.blend_mean
example : OrderFloors.normalize_mean_stmt := OrderFloors.normalize_mean
#print axioms OrderFloors.normalize_mean
example : OrderFloors.compatible_rows_stmt := OrderFloors.compatible_rows
#print axioms OrderFloors.compatible_rows
example : OrderFloors.mean_limits_stmt := OrderFloors.mean_limits
#print axioms OrderFloors.mean_limits
example : OrderFloors.realize_stmt := OrderFloors.realize
#print axioms OrderFloors.realize
example : OrderFloors.placed_stmt := OrderFloors.placed
#print axioms OrderFloors.placed
example : OrderFloors.simultaneous_spacing_stmt := OrderFloors.simultaneous_spacing
#print axioms OrderFloors.simultaneous_spacing
example : OrderFloors.rank_lt_stmt := OrderFloors.rank_lt
#print axioms OrderFloors.rank_lt
example : OrderFloors.chain_bound_stmt := OrderFloors.chain_bound
#print axioms OrderFloors.chain_bound
example : OrderFloors.cumulative_gap_stmt := OrderFloors.cumulative_gap
#print axioms OrderFloors.cumulative_gap
example : OrderFloors.other_edge_stmt := OrderFloors.other_edge
#print axioms OrderFloors.other_edge
example : OrderFloors.valid_wires_stmt := OrderFloors.valid_wires
#print axioms OrderFloors.valid_wires
example : OrderFloors.cheap_limit_stmt := OrderFloors.cheap_limit
#print axioms OrderFloors.cheap_limit
example : OrderFloors.wire_value_stmt := OrderFloors.wire_value
#print axioms OrderFloors.wire_value
example : OrderFloors.wires_contract_stmt := OrderFloors.wires_contract
#print axioms OrderFloors.wires_contract
example : OrderFloors.ladders_valid_stmt := OrderFloors.ladders_valid
#print axioms OrderFloors.ladders_valid
example : OrderFloors.sharp_bound_stmt := OrderFloors.sharp_bound
#print axioms OrderFloors.sharp_bound
example : OrderFloors.robust_iff_stmt := OrderFloors.robust_iff
#print axioms OrderFloors.robust_iff
example : OrderFloors.balance_stmt := OrderFloors.balance
#print axioms OrderFloors.balance
example : OrderFloors.threshold_bound_stmt := OrderFloors.threshold_bound
#print axioms OrderFloors.threshold_bound
example : OrderFloors.common_budget_stmt := OrderFloors.common_budget
#print axioms OrderFloors.common_budget
example : OrderFloors.common_threshold_stmt := OrderFloors.common_threshold
#print axioms OrderFloors.common_threshold

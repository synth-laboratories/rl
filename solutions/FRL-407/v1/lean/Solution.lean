import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace FrontierRL.Blocks
open Matrix
noncomputable section

/- A block payment is a noisy measurement of one reward mixture. -/

theorem pendingStock (a b h : ℝ) (ha : 0 ≤ a) (ha' : a ≤ h)
    (hb : 0 ≤ b) (hb' : b ≤ h) : |a-b| ≤ h := by
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem paymentConservation (Y R O : ℕ → ℝ)
    (h : ∀ i, Y i + O (i+1) = R i + O i) (m : ℕ) :
    (∑ i ∈ Finset.range m, Y i) - (∑ i ∈ Finset.range m, R i) = O 0 - O m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    linarith [h n]

theorem blockInterval (y R a b h e r : ℝ) (ha : 0 ≤ a) (ha' : a ≤ h)
    (hb : 0 ≤ b) (hb' : b ≤ h) (hc : y-R = a-b) (hr : |R-r| ≤ e) :
    |r-y| ≤ h+e := by
  have hj := abs_le.mp (pendingStock a b h ha ha' hb hb')
  have hq := abs_le.mp hr
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def energy {J : Type} [Fintype J] (V : Matrix J J ℝ) (x : J → ℝ) :=
  x ⬝ᵥ (V *ᵥ x)

def leverage {J : Type} [Fintype J] [DecidableEq J] (V : Matrix J J ℝ) (x : J → ℝ) :=
  energy V⁻¹ x

theorem energyNonneg {J : Type} [Fintype J] (V : Matrix J J ℝ) (x : J → ℝ)
    (h : V.PosSemidef) : 0 ≤ energy V x := by
  simpa [energy] using h.2 x

theorem inverseEnergy {J : Type} [Fintype J] [DecidableEq J] (V : Matrix J J ℝ)
    (x : J → ℝ) (h : V.PosDef) : 0 ≤ leverage V x := by
  exact energyNonneg _ _ h.inv.posSemidef

theorem updatedPositive {J : Type} [Fintype J] (V : Matrix J J ℝ) (x : J → ℝ)
    (h : V.PosDef) : (V+vecMulVec x x).PosDef := by
  have hx : (vecMulVec x x).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star x
  exact h.add_posSemidef hx

theorem determinantUpdate {J : Type} [Fintype J] [DecidableEq J] (V : Matrix J J ℝ)
    (x : J → ℝ) (h : V.PosDef) :
    (V+vecMulVec x x).det = V.det * (1+leverage V x) := by
  have hu : IsUnit V.det := isUnit_iff_ne_zero.mpr h.det_pos.ne'
  have he : vecMulVec x x = replicateCol Unit x * replicateRow Unit x := by
    ext i j
    simp [vecMulVec,mul_apply]
  rw [he, det_add_replicateCol_mul_replicateRow hu, det_unique (n := Unit), Matrix.mul_assoc]
  simp [leverage,energy,mul_apply,dotProduct,mulVec]

theorem traceUpdate {J : Type} [Fintype J] (V : Matrix J J ℝ)
    (x : J → ℝ) :
    (V+vecMulVec x x).trace = V.trace + ∑ j, x j ^ 2 := by
  rw [trace_add, trace_vecMulVec]
  simp [dotProduct,pow_two]

theorem detBound {J : Type} [Fintype J] [DecidableEq J]
    (V : Matrix J J ℝ) (h : V.PosDef) (a : ℝ) (ha : 0 < a)
    (ht : V.trace ≤ a * (Fintype.card J : ℝ)) :
    V.det ≤ a ^ Fintype.card J := by
  let z := h.isHermitian.eigenvalues
  have hz (i : J) : 0 < z i := h.eigenvalues_pos i
  have hs : ∑ i, z i ≤ a * (Fintype.card J : ℝ) := by
    rw [h.isHermitian.trace_eq_sum_eigenvalues] at ht
    simpa [z] using ht
  have hsum : ∑ i, (z i/a-1) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div,sub_nonpos,div_le_iff₀ ha]
    simpa [mul_comm] using hs
  have he : ∀ i, z i ≤ a * Real.exp (z i/a-1) := by
    intro i
    rw [mul_comm,← div_le_iff₀ ha]
    linarith [Real.add_one_le_exp (z i/a-1)]
  have hd : V.det = ∏ i, z i := by
    simpa [z] using h.isHermitian.det_eq_prod_eigenvalues
  rw [hd]
  refine (Finset.prod_le_prod (fun i _ => (hz i).le) (fun i _ => he i)).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr hsum)

theorem energyExpansion {J : Type} [Fintype J] (V : Matrix J J ℝ)
    (w y : J → ℝ) (c : ℝ) (h : V.IsHermitian) :
    energy V (w-c • y) =
      energy V w - 2*c*(w ⬝ᵥ (V *ᵥ y)) + c^2*energy V y := by
  have ht : V.transpose = V := by
    ext i j
    simpa using h.apply i j
  have he : y ⬝ᵥ (V *ᵥ w) = w ⬝ᵥ (V *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,ht,dotProduct_comm]
  simp only [energy, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [he]
  ring

theorem designCauchy {J : Type} [Fintype J] [DecidableEq J]
    (V : Matrix J J ℝ) (x w : J → ℝ) (h : V.PosDef) :
    (x ⬝ᵥ w)^2 ≤ leverage V x * energy V w := by
  by_cases hx : x = 0
  · simp [hx,leverage,energy]
  have hp : 0 < leverage V x := by
    simpa [leverage,energy] using h.inv.2 x hx
  have hm : V *ᵥ (V⁻¹ *ᵥ x) = x := by
    rw [mulVec_mulVec, mul_nonsing_inv V (isUnit_iff_ne_zero.mpr h.det_pos.ne'),one_mulVec]
  have he : energy V (V⁻¹ *ᵥ x) = leverage V x := by
    unfold leverage energy
    rw [hm,dotProduct_comm]
  let c := (x ⬝ᵥ w)/leverage V x
  have hs := energyNonneg V (w - c • (V⁻¹ *ᵥ x)) h.posSemidef
  rw [energyExpansion _ _ _ _ h.isHermitian, hm, he, dotProduct_comm w x] at hs
  unfold c at hs
  field_simp at hs
  linarith

theorem updateEnergy {J : Type} [Fintype J] (V : Matrix J J ℝ) (x w : J → ℝ) :
    energy (V + vecMulVec x x) w = energy V w + (x ⬝ᵥ w)^2 := by
  have he : vecMulVec x x *ᵥ w = (x ⬝ᵥ w) • x := by
    ext j
    simp [mulVec,vecMulVec,dotProduct, Finset.mul_sum,mul_comm,
      mul_left_comm]
  unfold energy
  rw [Matrix.add_mulVec, dotProduct_add, he, dotProduct_smul,
    smul_eq_mul, dotProduct_comm w x, pow_two]

def gram {J : Type} [DecidableEq J] (x : ℕ → J → ℝ) : ℕ → Matrix J J ℝ
  | 0 => 1
  | n+1 => gram x n + vecMulVec (x n) (x n)

theorem gramPositive {J : Type} [Fintype J] [DecidableEq J]
    (x : ℕ → J → ℝ) (n : ℕ) : (gram x n).PosDef := by
  induction n with
  | zero => exact PosDef.one
  | succ n ih => exact updatedPositive _ _ ih

theorem gramTrace {J : Type} [Fintype J] [DecidableEq J]
    (x : ℕ → J → ℝ) (n : ℕ) : (gram x n).trace =
      (Fintype.card J : ℝ) + ∑ i ∈ Finset.range n, ∑ j, x i j ^ 2 := by
  induction n with
  | zero => simp [gram]
  | succ n ih =>
    rw [gram,traceUpdate,ih,Finset.sum_range_succ,add_assoc]

theorem gramEnergy {J : Type} [Fintype J] [DecidableEq J]
    (x : ℕ → J → ℝ) (n : ℕ) (w : J → ℝ) :
    energy (gram x n) w = (∑ i, w i ^ 2) + ∑ i ∈ Finset.range n, (x i ⬝ᵥ w)^2 := by
  induction n with
  | zero => simp [gram,energy,dotProduct,pow_two]
  | succ n ih =>
    rw [gram,updateEnergy,ih,Finset.sum_range_succ,add_assoc]

def stops {J : Type} [Fintype J] [DecidableEq J] (x : ℕ → J → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, if 1 ≤ leverage (gram x i) (x i) then (1:ℕ) else 0

theorem geometricGrowth {J : Type} [Fintype J] [DecidableEq J]
    (x : ℕ → J → ℝ) (n : ℕ) : (2:ℝ)^stops x n ≤ (gram x n).det := by
  induction n with
  | zero => simp [gram,stops]
  | succ n ih =>
    have hs : stops x (n+1) = stops x n +
        if 1 ≤ leverage (gram x n) (x n) then 1 else 0 := Finset.sum_range_succ _ _
    rw [hs, pow_add, gram,determinantUpdate _ _ (gramPositive x n)]
    refine mul_le_mul ih ?_ (by positivity) (gramPositive x n).det_pos.le
    have h := inverseEnergy _ (x n) (gramPositive x n)
    split
    · rw [pow_one]; linarith
    · rw [pow_zero]; linarith

theorem matrixStopBound {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (x : ℕ → J → ℝ) (n : ℕ) (T : ℝ) (ht : 0 ≤ T)
    (hx : (∑ i ∈ Finset.range n, ∑ j, x i j ^ 2) ≤ T) :
    (2:ℝ)^stops x n ≤ (1+T/Fintype.card J)^Fintype.card J := by
  have hJ : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  refine (geometricGrowth x n).trans (detBound _ (gramPositive x n) _ (by positivity) ?_)
  rw [gramTrace,add_mul,one_mul,div_mul_cancel₀ _ hJ.ne']
  exact add_le_add_left hx _

def feature {J : Type} (v : J → ℝ) (m H : ℝ) :=
  (Real.sqrt (m+H^2))⁻¹ • v

theorem featureTrace {J : Type} [Fintype J] (v : J → ℝ) (m H : ℝ)
    (hm : 0 < m) (hn : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = m) :
    (∑ i, feature v m H i ^ 2) ≤ m := by
  have ha : (∑ i, v i ^ 2) ≤ m^2 := by
    calc
      _ ≤ ∑ i, v i*m := Finset.sum_le_sum (fun i _ => by
        rw [pow_two]
        apply mul_le_mul_of_nonneg_left _ (hn i)
        exact (Finset.single_le_sum (s := Finset.univ) (fun j _ => hn j)
          (Finset.mem_univ i)).trans hs.le)
      _ = m^2 := by rw [← Finset.sum_mul,hs,pow_two]
  have hb : 0 < m+H^2 := by positivity
  simp only [feature,Pi.smul_apply,smul_eq_mul,mul_pow,inv_pow,Real.sq_sqrt hb.le]
  rw [← Finset.mul_sum,inv_mul_le_iff₀ hb]
  nlinarith [mul_nonneg (sq_nonneg H) hm.le]

theorem designLengthBound {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (v : ℕ → J → ℝ) (m : ℕ → ℝ) (H : ℝ) (n : ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∀ i j, 0 ≤ v i j)
    (hs : ∀ i, ∑ j, v i j = m i) :
    (2:ℝ)^stops (fun i => feature (v i) (m i) H) n ≤
      (1+(∑ i ∈ Finset.range n, m i)/Fintype.card J)^Fintype.card J := by
  exact matrixStopBound _ _ _ (Finset.sum_nonneg (fun i _ => (hm i).le))
    (Finset.sum_le_sum (fun i _ => featureTrace _ _ _ (hm i) (hn i) (hs i)))

theorem intervalDisagreement (a b y H e : ℝ) (ha : |a-y| ≤ H+e)
    (hb : |b-y| ≤ H+e) : |a-b| ≤ 2*(H+e) := by
  have hc := abs_le.mp ha
  have hd := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem normalizedDisagreement {J : Type} [Fintype J] (v r u : J → ℝ)
    (H m z y e : ℝ) (hh : 0 ≤ H) (hm : 1 ≤ m) (hz : 0 ≤ z)
    (he : e ≤ Real.sqrt (z*m)+1)
    (hr : |v ⬝ᵥ r - y| ≤ H+e) (hu : |v ⬝ᵥ u - y| ≤ H+e) :
    |feature v m H ⬝ᵥ (u-r)| ≤ 2*(Real.sqrt z+2) := by
  have hs : 0 < m+H^2 := by linarith [sq_nonneg H]
  have hH : H ≤ Real.sqrt (m+H^2) := by
    have hq := Real.sqrt_le_sqrt (show H^2 ≤ m+H^2 by linarith)
    rwa [Real.sqrt_sq hh] at hq
  have hM : Real.sqrt m ≤ Real.sqrt (m+H^2) := Real.sqrt_le_sqrt (by nlinarith)
  have ho : 1 ≤ Real.sqrt (m+H^2) := by
    have he' := Real.sqrt_le_sqrt (show 1 ≤ m+H^2 by nlinarith)
    simpa using he'
  have hp := mul_le_mul_of_nonneg_left hM (Real.sqrt_nonneg z)
  rw [Real.sqrt_mul hz] at he
  rw [feature, smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr
    (Real.sqrt_pos.mpr hs)),inv_mul_le_iff₀ (Real.sqrt_pos.mpr hs),dotProduct_sub]
  have hd := intervalDisagreement _ _ _ _ _ hu hr
  linarith

theorem boxEnergy {J : Type} [Fintype J] [DecidableEq J]
    (x : ℕ → J → ℝ) (n : ℕ) (w : J → ℝ) (z M : ℝ)
    (hm : n ≤ M) (hw : ∀ i, |w i| ≤ 1)
    (h : ∀ i ∈ Finset.range n, |x i ⬝ᵥ w| ≤ 2*(Real.sqrt z+2)) :
    energy (gram x n) w ≤ (Fintype.card J : ℝ) + 4*(Real.sqrt z+2)^2*M := by
  have ha : (∑ i, w i ^ 2) ≤ (Fintype.card J : ℝ) := by
    have ht (i : J) : w i ^ 2 ≤ 1 := by
      have hb := abs_le.mp (hw i)
      nlinarith
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => ht j)
  have hb : (∑ i ∈ Finset.range n, (x i ⬝ᵥ w)^2) ≤
      ∑ _ ∈ Finset.range n, (2*(Real.sqrt z+2))^2 := by
    apply Finset.sum_le_sum
    intro i hi
    simpa using pow_le_pow_left₀ (abs_nonneg _) (h i hi) 2
  rw [gramEnergy]
  refine add_le_add ha (hb.trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg (Real.sqrt z+2))]

theorem scoreOvershoot {J : Type} [Fintype J] [DecidableEq J]
    (V : Matrix J J ℝ) (w v : J → ℝ) (i : J) (Q m H : ℝ)
    (h : V.PosDef) (hm : 1 ≤ m)
    (hw : energy V w ≤ Q^2) (hi : |w i| ≤ 1)
    (hp : leverage V v ≤ m-1+H^2) (hq : 1 ≤ Q) :
    |(v + Pi.single i 1) ⬝ᵥ w| ≤ 2*Q*Real.sqrt (m+H^2) := by
  have hs : 0 ≤ m+H^2 := by nlinarith
  have ha := (designCauchy V v w h).trans
    (mul_le_mul (hp.trans (show m-1+H^2 ≤ m+H^2 by linarith))
      hw (energyNonneg V w h.posSemidef) hs)
  have ho : 1 ≤ Real.sqrt (m+H^2) := by
    simpa using Real.sqrt_le_sqrt (show 1 ≤ m+H^2 by nlinarith)
  have hb : |v ⬝ᵥ w| ≤ Q*Real.sqrt (m+H^2) := by
    have hc := Real.sqrt_le_sqrt ha
    rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul hs, Real.sqrt_sq (by linarith : 0 ≤ Q)] at hc
    rwa [mul_comm]
  have hd : 1 ≤ Q*Real.sqrt (m+H^2) := by nlinarith
  rw [add_dotProduct,single_dotProduct,one_mul]
  exact (abs_add_le _ _).trans (by linarith)

theorem jointBlockError {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (v : ℕ → J → ℝ) (m y e : ℕ → ℝ) (n : ℕ)
    (r u last : J → ℝ) (i : J) (H z M : ℝ)
    (hh : 0 ≤ H) (hz : 0 ≤ z) (hm : ∀ j, 1 ≤ m j) (hn : n ≤ M)
    (he : ∀ j < n, e j ≤ Real.sqrt (z*m j)+1)
    (hr : ∀ j < n, |v j ⬝ᵥ r - y j| ≤ H+e j)
    (hu : ∀ j < n, |v j ⬝ᵥ u - y j| ≤ H+e j)
    (hrb : ∀ k, r k ∈ Set.Icc (0:ℝ) 1)
    (hub : ∀ k, u k ∈ Set.Icc (0:ℝ) 1)
    (hlast : v n = last+Pi.single i 1)
    (hp : leverage (gram (fun j => feature (v j) (m j) H) n) last ≤ m n-1+H^2) :
    |v n ⬝ᵥ (u-r)| ≤ 2 * Real.sqrt ((Fintype.card J : ℝ) +
      4*(Real.sqrt z+2)^2*M) * Real.sqrt (m n+H^2) := by
  let x := fun j => feature (v j) (m j) H
  have hd (j : ℕ) (hj : j ∈ Finset.range n) :
      |x j ⬝ᵥ (u-r)| ≤ 2*(Real.sqrt z+2) := by
    have h := Finset.mem_range.mp hj
    exact normalizedDisagreement _ _ _ _ _ _ _ _ hh (hm j) hz (he j h) (hr j h) (hu j h)
  have hb (k : J) : |(u-r) k| ≤ 1 := by
    have ha := hrb k
    have hc := hub k
    rw [Pi.sub_apply,abs_le]
    constructor <;> linarith [ha.1, ha.2, hc.1, hc.2]
  have hc : (1:ℝ) ≤ Fintype.card J := by
    exact_mod_cast (show 1 ≤ Fintype.card J from Fintype.card_pos)
  have hM : 0 ≤ M := (Nat.cast_nonneg _).trans hn
  have hlarge : 1 ≤ (Fintype.card J : ℝ) + 4*(Real.sqrt z+2)^2*M :=
    hc.trans (le_add_of_nonneg_right (by positivity))
  rw [hlast]
  refine scoreOvershoot _ _ _ _ _ _ _ (gramPositive x n) (hm n) ?_ (hb i) hp ?_
  · rw [Real.sq_sqrt (zero_le_one.trans hlarge)]
    exact boxEnergy _ _ _ _ _ hn hb hd
  · simpa using Real.sqrt_le_sqrt hlarge

theorem sumRoot {I : Type} (s : Finset I) (v : I → ℝ)
    (h : ∀ i ∈ s, 0 ≤ v i) :
    ∑ i ∈ s, Real.sqrt (v i) ≤ Real.sqrt (s.card * ∑ i ∈ s, v i) := by
  have he := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ))
    (fun i => Real.sqrt (v i))
  have hr : ∑ i ∈ s, Real.sqrt (v i)^2 = ∑ i ∈ s, v i :=
    Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (h i hi))
  simp only [one_mul,one_pow,hr,Finset.sum_const,nsmul_eq_mul,mul_one] at he
  simpa [Real.sqrt_sq (Finset.sum_nonneg (s := s) (fun i _ => Real.sqrt_nonneg (v i)))]
    using Real.sqrt_le_sqrt he

theorem sumWidth (n : ℕ) (m : ℕ → ℝ) (H Q T M : ℝ) (v : ℕ → ℝ)
    (hm : ∀ j, 0 ≤ m j) (ht : ∑ j ∈ Finset.range n, m j = T)
    (hn : n ≤ M) (hq : 0 ≤ Q)
    (hd : ∀ j < n, v j ≤ Q*Real.sqrt (m j+H^2)) :
    ∑ j ∈ Finset.range n, v j ≤ Q*Real.sqrt (M*(T+M*H^2)) := by
  have hb := sumRoot (Finset.range n) (fun j => m j+H^2)
    (fun j _ => add_nonneg (hm j) (sq_nonneg H))
  rw [Finset.sum_add_distrib,ht,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hb
  have ht' : 0 ≤ T := ht ▸ Finset.sum_nonneg (s := Finset.range n) (fun j _ => hm j)
  refine (Finset.sum_le_sum (fun j hj => hd j (Finset.mem_range.mp hj))).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (hb.trans (Real.sqrt_le_sqrt ?_)) hq
  exact mul_le_mul hn (add_le_add_left (mul_le_mul_of_nonneg_right hn (sq_nonneg H)) _)
    (by positivity) ((Nat.cast_nonneg _).trans hn)

theorem aggregateRewardBound {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (v : ℕ → J → ℝ) (m y e : ℕ → ℝ) (n : ℕ)
    (r : J → ℝ) (u last : ℕ → J → ℝ) (i : ℕ → J) (H z M T : ℝ)
    (hh : 0 ≤ H) (hz : 0 ≤ z) (hm : ∀ j, 1 ≤ m j) (hn : n ≤ M)
    (ht : ∑ j ∈ Finset.range n, m j = T)
    (he : ∀ j < n, e j ≤ Real.sqrt (z*m j)+1)
    (hr : ∀ j < n, |v j ⬝ᵥ r - y j| ≤ H+e j)
    (hu : ∀ k < n, ∀ j < k, |v j ⬝ᵥ u k - y j| ≤ H+e j)
    (hrb : ∀ j, r j ∈ Set.Icc (0:ℝ) 1)
    (hub : ∀ k < n, ∀ j, u k j ∈ Set.Icc (0:ℝ) 1)
    (hlast : ∀ j < n, v j = last j+Pi.single (i j) 1)
    (hp : ∀ j < n, leverage (gram (fun b => feature (v b) (m b) H) j)
      (last j) ≤ m j-1+H^2) :
    ∑ j ∈ Finset.range n, |v j ⬝ᵥ (u j-r)| ≤ 2 * Real.sqrt ((Fintype.card J : ℝ) +
      4*(Real.sqrt z+2)^2*M) * Real.sqrt (M*(T+M*H^2)) := by
  refine sumWidth n m H _ T M _ (fun j => by linarith [hm j]) ht hn (by positivity) ?_
  intro k hk
  have hc : (k:ℝ) ≤ n := by exact_mod_cast hk.le
  exact jointBlockError v m y e k r (u k) (last k) (i k) H z M hh hz hm (hc.trans hn)
    (fun j hj => he j (hj.trans hk)) (fun j hj => hr j (hj.trans hk))
    (hu k hk) hrb (hub k hk) (hlast k hk) (hp k hk)

theorem distanceExpectation {J : Type} [Fintype J]
    (p q h : J → ℝ) (D c : ℝ)
    (hp : ∑ j, p j = 1) (hq : ∑ j, q j = 1)
    (hd : 0 ≤ D) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ D)
    (hc : ∑ j, |p j-q j| ≤ 2*c) :
    p ⬝ᵥ h - q ⬝ᵥ h ≤ D*c := by
  have he : p ⬝ᵥ h - q ⬝ᵥ h = ∑ j, (p j - q j)*(h j-D/2) := by
    simp_rw [mul_sub,sub_mul]
    unfold dotProduct
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul,hp,hq]
    ring
  rw [he]
  have hf (i : J) : (p i-q i)*(h i-D/2) ≤ |p i-q i| * (D/2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [(hh i).1],by linarith [(hh i).2]⟩) (abs_nonneg _)
  refine (Finset.sum_le_sum (fun j _ => hf j)).trans ?_
  rw [← Finset.sum_mul]
  linarith [mul_le_mul_of_nonneg_right hc hd]

theorem bellmanVisit {J : Type} [Fintype J]
    (p q h : J → ℝ) (D c rho g u r s : ℝ)
    (hp : ∑ j, p j = 1) (hq : ∑ j, q j = 1)
    (hd : 0 ≤ D) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ D)
    (hc : ∑ j, |p j-q j| ≤ 2*c) (hg : rho ≤ g)
    (he : g+s = u + p ⬝ᵥ h) :
    rho - r ≤ (u-r) + D*c + (q ⬝ᵥ h - s) := by
  linarith [distanceExpectation p q h D c hp hq hd hh hc]

theorem telescopingCount (n v : ℝ) (hn : 0 < n) (hv : 0 ≤ v) (hl : v ≤ n) :
    v/Real.sqrt n ≤ (1+Real.sqrt 2)*(Real.sqrt (n+v)-Real.sqrt n) := by
  have hs := Real.sqrt_le_sqrt (show n+v ≤ 2*n by linarith)
  rw [Real.sqrt_mul (by norm_num)] at hs
  have hx : Real.sqrt n ≤ Real.sqrt (n+v) := Real.sqrt_le_sqrt (by linarith)
  have he : v = (Real.sqrt (n+v)+Real.sqrt n)*(Real.sqrt (n+v)-Real.sqrt n) := by
    nlinarith [Real.sq_sqrt hn.le, Real.sq_sqrt (add_nonneg hn.le hv)]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hn)]
  linarith [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hx)]

theorem countSum (N v : ℕ → ℝ) (n : ℕ)
    (hz : N 0 = 0) (ha : ∀ i, N (i+1) = N i + v i)
    (hp : ∀ i, N i = 0 ∨ 1 ≤ N i) (hv : ∀ i, 0 ≤ v i)
    (hc : ∀ i, v i ≤ max 1 (N i)) :
    (∑ i ∈ Finset.range n, v i / Real.sqrt (max 1 (N i))) ≤
        (1+Real.sqrt 2)*Real.sqrt (N n) := by
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    rw [Finset.sum_range_succ,ha]
    rcases hp n with he|he
    · rw [he,Real.sqrt_zero,mul_zero] at ih
      rw [he,zero_add]
      have h := hc n
      rw [he,max_eq_left (by norm_num)] at h
      rw [max_eq_left (by norm_num),Real.sqrt_one,div_one]
      have hl : v n ≤ Real.sqrt (v n) := by
        have hr := Real.sqrt_le_sqrt (show v n^2 ≤ v n by nlinarith [hv n])
        rwa [Real.sqrt_sq (hv n)] at hr
      linarith [mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg (v n))]
    · have h := hc n
      rw [max_eq_right he] at h ⊢
      linarith [telescopingCount (N n) (v n) (by linarith) (hv n) h]

theorem totalCount {J : Type} [Fintype J] (N v : J → ℕ → ℝ) (n : ℕ)
    (hz : ∀ j, N j 0 = 0) (ha : ∀ j i, N j (i+1) = N j i + v j i)
    (hp : ∀ j i, N j i = 0 ∨ 1 ≤ N j i) (hv : ∀ j i, 0 ≤ v j i)
    (hc : ∀ j i, v j i ≤ max 1 (N j i)) :
    (∑ i ∈ Finset.range n, ∑ j, v j i / Real.sqrt (max 1 (N j i))) ≤
        (1+Real.sqrt 2)*Real.sqrt (Fintype.card J * ∑ j, N j n) := by
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun j _ =>
    countSum (N j) (v j) n (hz j) (ha j) (hp j) (hv j) (hc j))).trans ?_
  rw [← Finset.mul_sum]
  have hn (j : J) : 0 ≤ N j n := by rcases hp j n with h|h <;> linarith
  exact mul_le_mul_of_nonneg_left (sumRoot Finset.univ
    (fun j => N j n) (fun j _ => hn j)) (by positivity)

theorem eventRegret (N : ℕ) (r w p a b : ℕ → ℝ)
    (T D z M Q C K H : ℝ)
    (hd : 0 ≤ D) (hn : N ≤ M)
    (he : ∀ j < N, r j ≤ w j + p j + a j + b j + D)
    (hw : ∑ j ∈ Finset.range N, w j ≤ 2*Q*Real.sqrt (M*(T+M*H^2)))
    (hp : ∑ j ∈ Finset.range N, p j ≤ D*C*(1+Real.sqrt 2)*Real.sqrt (K*T))
    (ha : ∑ j ∈ Finset.range N, a j ≤ Real.sqrt (z*M*T))
    (hb : ∑ j ∈ Finset.range N, b j ≤ D*Real.sqrt (2*z*T)) :
    ∑ j ∈ Finset.range N, r j ≤ 2*Q*Real.sqrt (M*(T+M*H^2)) + Real.sqrt (z*M*T)
      + D*C*(1+Real.sqrt 2)*Real.sqrt (K*T) + D*M + D*Real.sqrt (2*z*T) := by
  refine (Finset.sum_le_sum (fun j hj => he j (Finset.mem_range.mp hj))).trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hn hd]

theorem eventExpectation {Ω : Type} [Fintype Ω] (p r bad : Ω → ℝ) (b T : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hu : ∑ i, p i = 1) (ht : 0 ≤ T)
    (hr : ∀ i, r i ≤ b+T*bad i) (hb : ∑ i, p i*bad i ≤ 1/(T+1)) :
    ∑ i, p i*r i ≤ b+1 := by
  refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hr i) (hp i))).trans ?_
  simp_rw [mul_add, mul_left_comm (p _) T]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hu,one_mul,← Finset.mul_sum]
  apply add_le_add_left
  refine (mul_le_mul_of_nonneg_left hb ht).trans ?_
  rw [← mul_div_assoc, mul_one, div_le_one (by linarith : 0 < T+1)]
  linarith

theorem coinInformation (T : ℝ) (h : 1 ≤ T) :
    T/4 * ((1/(4*T))/(1-1/(4*T))) ≤ 1/12 := by
  have hp : 0 < T := by linarith
  have hq : 0 < 1-1/(4*T) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  rw [← mul_div_assoc,div_le_iff₀ hq]
  field_simp
  linarith

theorem coinRegret (T p q c : ℝ) (ht : 0 < T) (hp : p ≤ 1/2)
    (hq : (q-p)^2 ≤ c/2) (hc : c ≤ 1/12) :
    Real.sqrt T/16 ≤ T * (1-q) * (1/(4*Real.sqrt T)) := by
  have h : q ≤ 3/4 := by nlinarith
  have ha := Real.sqrt_pos.mpr ht
  field_simp
  nlinarith [Real.sq_sqrt ht.le]

theorem unidentifiedPayment (x y m : ℝ) (h : x+y=m) :
    m/2 ≤ m-x ∨ m/2 ≤ m-y := by
  by_cases h' : x ≤ m/2
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem maximumOfCosts (x y r : ℝ) (h : x/16 ≤ r) (g : y/2 ≤ r) :
    (x+y)/18 ≤ r := by
  linarith

end

-- Target comparisons and dependency checks.
example : ∀ (a b h : ℝ) (_ha : 0 ≤ a) (_ha' : a ≤ h) (_hb : 0 ≤ b) (_hb' : b ≤ h), |a-b| ≤ h := FrontierRL.Blocks.pendingStock
#print axioms FrontierRL.Blocks.pendingStock
example : ∀ (Y R O : ℕ → ℝ) (_h : ∀ i, Y i + O (i+1) = R i + O i) (m : ℕ), (∑ i ∈ Finset.range m, Y i) - (∑ i ∈ Finset.range m, R i) = O 0 - O m := FrontierRL.Blocks.paymentConservation
#print axioms FrontierRL.Blocks.paymentConservation
example : ∀ (y R a b h e r : ℝ) (_ha : 0 ≤ a) (_ha' : a ≤ h) (_hb : 0 ≤ b) (_hb' : b ≤ h) (_hc : y-R = a-b) (_hr : |R-r| ≤ e), |r-y| ≤ h+e := FrontierRL.Blocks.blockInterval
#print axioms FrontierRL.Blocks.blockInterval
example : ∀ {J : Type} [Fintype J] (V : Matrix J J ℝ) (x : J → ℝ) (_h : V.PosSemidef), 0 ≤ energy V x := FrontierRL.Blocks.energyNonneg
#print axioms FrontierRL.Blocks.energyNonneg
example : ∀ {J : Type} [Fintype J] [DecidableEq J] (V : Matrix J J ℝ) (x : J → ℝ) (_h : V.PosDef), 0 ≤ leverage V x := FrontierRL.Blocks.inverseEnergy
#print axioms FrontierRL.Blocks.inverseEnergy
example : ∀ {J : Type} [Fintype J] (V : Matrix J J ℝ) (x : J → ℝ) (_h : V.PosDef), (V+vecMulVec x x).PosDef := FrontierRL.Blocks.updatedPositive
#print axioms FrontierRL.Blocks.updatedPositive
example : ∀ {J : Type} [Fintype J] [DecidableEq J] (V : Matrix J J ℝ) (x : J → ℝ) (_h : V.PosDef), (V+vecMulVec x x).det = V.det * (1+leverage V x) := FrontierRL.Blocks.determinantUpdate
#print axioms FrontierRL.Blocks.determinantUpdate
example : ∀ {J : Type} [Fintype J] (V : Matrix J J ℝ) (x : J → ℝ), (V+vecMulVec x x).trace = V.trace + ∑ j, x j ^ 2 := FrontierRL.Blocks.traceUpdate
#print axioms FrontierRL.Blocks.traceUpdate
example : ∀ {J : Type} [Fintype J] [DecidableEq J] (V : Matrix J J ℝ) (_h : V.PosDef) (a : ℝ) (_ha : 0 < a) (_ht : V.trace ≤ a * (Fintype.card J : ℝ)), V.det ≤ a ^ Fintype.card J := FrontierRL.Blocks.detBound
#print axioms FrontierRL.Blocks.detBound
example : ∀ {J : Type} [Fintype J] (V : Matrix J J ℝ) (w y : J → ℝ) (c : ℝ) (_h : V.IsHermitian), energy V (w-c • y) = energy V w - 2*c*(w ⬝ᵥ (V *ᵥ y)) + c^2*energy V y := FrontierRL.Blocks.energyExpansion
#print axioms FrontierRL.Blocks.energyExpansion
example : ∀ {J : Type} [Fintype J] [DecidableEq J] (V : Matrix J J ℝ) (x w : J → ℝ) (_h : V.PosDef), (x ⬝ᵥ w)^2 ≤ leverage V x * energy V w := FrontierRL.Blocks.designCauchy
#print axioms FrontierRL.Blocks.designCauchy
example : ∀ {J : Type} [Fintype J] (V : Matrix J J ℝ) (x w : J → ℝ), energy (V + vecMulVec x x) w = energy V w + (x ⬝ᵥ w)^2 := FrontierRL.Blocks.updateEnergy
#print axioms FrontierRL.Blocks.updateEnergy
example : ∀ {J : Type} [Fintype J] [DecidableEq J] (x : ℕ → J → ℝ) (n : ℕ), (gram x n).PosDef := FrontierRL.Blocks.gramPositive
#print axioms FrontierRL.Blocks.gramPositive
example : ∀ {J : Type} [Fintype J] [DecidableEq J] (x : ℕ → J → ℝ) (n : ℕ), (gram x n).trace = (Fintype.card J : ℝ) + ∑ i ∈ Finset.range n, ∑ j, x i j ^ 2 := FrontierRL.Blocks.gramTrace
#print axioms FrontierRL.Blocks.gramTrace
example : ∀ {J : Type} [Fintype J] [DecidableEq J] (x : ℕ → J → ℝ) (n : ℕ) (w : J → ℝ), energy (gram x n) w = (∑ i, w i ^ 2) + ∑ i ∈ Finset.range n, (x i ⬝ᵥ w)^2 := FrontierRL.Blocks.gramEnergy
#print axioms FrontierRL.Blocks.gramEnergy
example : ∀ {J : Type} [Fintype J] [DecidableEq J] (x : ℕ → J → ℝ) (n : ℕ), (2:ℝ)^stops x n ≤ (gram x n).det := FrontierRL.Blocks.geometricGrowth
#print axioms FrontierRL.Blocks.geometricGrowth
example : ∀ {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] (x : ℕ → J → ℝ) (n : ℕ) (T : ℝ) (_ht : 0 ≤ T) (_hx : (∑ i ∈ Finset.range n, ∑ j, x i j ^ 2) ≤ T), (2:ℝ)^stops x n ≤ (1+T/Fintype.card J)^Fintype.card J := FrontierRL.Blocks.matrixStopBound
#print axioms FrontierRL.Blocks.matrixStopBound
example : ∀ {J : Type} [Fintype J] (v : J → ℝ) (m H : ℝ) (_hm : 0 < m) (_hn : ∀ i, 0 ≤ v i) (_hs : ∑ i, v i = m), (∑ i, feature v m H i ^ 2) ≤ m := FrontierRL.Blocks.featureTrace
#print axioms FrontierRL.Blocks.featureTrace
example : ∀ {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] (v : ℕ → J → ℝ) (m : ℕ → ℝ) (H : ℝ) (n : ℕ) (_hm : ∀ i, 0 < m i) (_hn : ∀ i j, 0 ≤ v i j) (_hs : ∀ i, ∑ j, v i j = m i), (2:ℝ)^stops (fun i => feature (v i) (m i) H) n ≤ (1+(∑ i ∈ Finset.range n, m i)/Fintype.card J)^Fintype.card J := FrontierRL.Blocks.designLengthBound
#print axioms FrontierRL.Blocks.designLengthBound
example : ∀ (a b y H e : ℝ) (_ha : |a-y| ≤ H+e) (_hb : |b-y| ≤ H+e), |a-b| ≤ 2*(H+e) := FrontierRL.Blocks.intervalDisagreement
#print axioms FrontierRL.Blocks.intervalDisagreement
example : ∀ {J : Type} [Fintype J] (v r u : J → ℝ) (H m z y e : ℝ) (_hh : 0 ≤ H) (_hm : 1 ≤ m) (_hz : 0 ≤ z) (_he : e ≤ Real.sqrt (z*m)+1) (_hr : |v ⬝ᵥ r - y| ≤ H+e) (_hu : |v ⬝ᵥ u - y| ≤ H+e), |feature v m H ⬝ᵥ (u-r)| ≤ 2*(Real.sqrt z+2) := FrontierRL.Blocks.normalizedDisagreement
#print axioms FrontierRL.Blocks.normalizedDisagreement
example : ∀ {J : Type} [Fintype J] [DecidableEq J] (x : ℕ → J → ℝ) (n : ℕ) (w : J → ℝ) (z M : ℝ) (_hm : n ≤ M) (_hw : ∀ i, |w i| ≤ 1) (_h : ∀ i ∈ Finset.range n, |x i ⬝ᵥ w| ≤ 2*(Real.sqrt z+2)), energy (gram x n) w ≤ (Fintype.card J : ℝ) + 4*(Real.sqrt z+2)^2*M := FrontierRL.Blocks.boxEnergy
#print axioms FrontierRL.Blocks.boxEnergy
example : ∀ {J : Type} [Fintype J] [DecidableEq J] (V : Matrix J J ℝ) (w v : J → ℝ) (i : J) (Q m H : ℝ) (_h : V.PosDef) (_hm : 1 ≤ m) (_hw : energy V w ≤ Q^2) (_hi : |w i| ≤ 1) (_hp : leverage V v ≤ m-1+H^2) (_hq : 1 ≤ Q), |(v + Pi.single i 1) ⬝ᵥ w| ≤ 2*Q*Real.sqrt (m+H^2) := FrontierRL.Blocks.scoreOvershoot
#print axioms FrontierRL.Blocks.scoreOvershoot
example : ∀ {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] (v : ℕ → J → ℝ) (m y e : ℕ → ℝ) (n : ℕ) (r u last : J → ℝ) (i : J) (H z M : ℝ) (_hh : 0 ≤ H) (_hz : 0 ≤ z) (_hm : ∀ j, 1 ≤ m j) (_hn : n ≤ M) (_he : ∀ j < n, e j ≤ Real.sqrt (z*m j)+1) (_hr : ∀ j < n, |v j ⬝ᵥ r - y j| ≤ H+e j) (_hu : ∀ j < n, |v j ⬝ᵥ u - y j| ≤ H+e j) (_hrb : ∀ k, r k ∈ Set.Icc (0:ℝ) 1) (_hub : ∀ k, u k ∈ Set.Icc (0:ℝ) 1) (_hlast : v n = last+Pi.single i 1) (_hp : leverage (gram (fun j => feature (v j) (m j) H) n) last ≤ m n-1+H^2), |v n ⬝ᵥ (u-r)| ≤ 2 * Real.sqrt ((Fintype.card J : ℝ) + 4*(Real.sqrt z+2)^2*M) * Real.sqrt (m n+H^2) := FrontierRL.Blocks.jointBlockError
#print axioms FrontierRL.Blocks.jointBlockError
example : ∀ {I : Type} (s : Finset I) (v : I → ℝ) (_h : ∀ i ∈ s, 0 ≤ v i), ∑ i ∈ s, Real.sqrt (v i) ≤ Real.sqrt (s.card * ∑ i ∈ s, v i) := FrontierRL.Blocks.sumRoot
#print axioms FrontierRL.Blocks.sumRoot
example : ∀ (n : ℕ) (m : ℕ → ℝ) (H Q T M : ℝ) (v : ℕ → ℝ) (_hm : ∀ j, 0 ≤ m j) (_ht : ∑ j ∈ Finset.range n, m j = T) (_hn : n ≤ M) (_hq : 0 ≤ Q) (_hd : ∀ j < n, v j ≤ Q*Real.sqrt (m j+H^2)), ∑ j ∈ Finset.range n, v j ≤ Q*Real.sqrt (M*(T+M*H^2)) := FrontierRL.Blocks.sumWidth
#print axioms FrontierRL.Blocks.sumWidth
example : ∀ {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] (v : ℕ → J → ℝ) (m y e : ℕ → ℝ) (n : ℕ) (r : J → ℝ) (u last : ℕ → J → ℝ) (i : ℕ → J) (H z M T : ℝ) (_hh : 0 ≤ H) (_hz : 0 ≤ z) (_hm : ∀ j, 1 ≤ m j) (_hn : n ≤ M) (_ht : ∑ j ∈ Finset.range n, m j = T) (_he : ∀ j < n, e j ≤ Real.sqrt (z*m j)+1) (_hr : ∀ j < n, |v j ⬝ᵥ r - y j| ≤ H+e j) (_hu : ∀ k < n, ∀ j < k, |v j ⬝ᵥ u k - y j| ≤ H+e j) (_hrb : ∀ j, r j ∈ Set.Icc (0:ℝ) 1) (_hub : ∀ k < n, ∀ j, u k j ∈ Set.Icc (0:ℝ) 1) (_hlast : ∀ j < n, v j = last j+Pi.single (i j) 1) (_hp : ∀ j < n, leverage (gram (fun b => feature (v b) (m b) H) j) (last j) ≤ m j-1+H^2), ∑ j ∈ Finset.range n, |v j ⬝ᵥ (u j-r)| ≤ 2 * Real.sqrt ((Fintype.card J : ℝ) + 4*(Real.sqrt z+2)^2*M) * Real.sqrt (M*(T+M*H^2)) := FrontierRL.Blocks.aggregateRewardBound
#print axioms FrontierRL.Blocks.aggregateRewardBound
example : ∀ {J : Type} [Fintype J] (p q h : J → ℝ) (D c : ℝ) (_hp : ∑ j, p j = 1) (_hq : ∑ j, q j = 1) (_hd : 0 ≤ D) (_hh : ∀ j, 0 ≤ h j ∧ h j ≤ D) (_hc : ∑ j, |p j-q j| ≤ 2*c), p ⬝ᵥ h - q ⬝ᵥ h ≤ D*c := FrontierRL.Blocks.distanceExpectation
#print axioms FrontierRL.Blocks.distanceExpectation
example : ∀ {J : Type} [Fintype J] (p q h : J → ℝ) (D c rho g u r s : ℝ) (_hp : ∑ j, p j = 1) (_hq : ∑ j, q j = 1) (_hd : 0 ≤ D) (_hh : ∀ j, 0 ≤ h j ∧ h j ≤ D) (_hc : ∑ j, |p j-q j| ≤ 2*c) (_hg : rho ≤ g) (_he : g+s = u + p ⬝ᵥ h), rho - r ≤ (u-r) + D*c + (q ⬝ᵥ h - s) := FrontierRL.Blocks.bellmanVisit
#print axioms FrontierRL.Blocks.bellmanVisit
example : ∀ (n v : ℝ) (_hn : 0 < n) (_hv : 0 ≤ v) (_hl : v ≤ n), v/Real.sqrt n ≤ (1+Real.sqrt 2)*(Real.sqrt (n+v)-Real.sqrt n) := FrontierRL.Blocks.telescopingCount
#print axioms FrontierRL.Blocks.telescopingCount
example : ∀ (N v : ℕ → ℝ) (n : ℕ) (_hz : N 0 = 0) (_ha : ∀ i, N (i+1) = N i + v i) (_hp : ∀ i, N i = 0 ∨ 1 ≤ N i) (_hv : ∀ i, 0 ≤ v i) (_hc : ∀ i, v i ≤ max 1 (N i)), (∑ i ∈ Finset.range n, v i / Real.sqrt (max 1 (N i))) ≤ (1+Real.sqrt 2)*Real.sqrt (N n) := FrontierRL.Blocks.countSum
#print axioms FrontierRL.Blocks.countSum
example : ∀ {J : Type} [Fintype J] (N v : J → ℕ → ℝ) (n : ℕ) (_hz : ∀ j, N j 0 = 0) (_ha : ∀ j i, N j (i+1) = N j i + v j i) (_hp : ∀ j i, N j i = 0 ∨ 1 ≤ N j i) (_hv : ∀ j i, 0 ≤ v j i) (_hc : ∀ j i, v j i ≤ max 1 (N j i)), (∑ i ∈ Finset.range n, ∑ j, v j i / Real.sqrt (max 1 (N j i))) ≤ (1+Real.sqrt 2)*Real.sqrt (Fintype.card J * ∑ j, N j n) := FrontierRL.Blocks.totalCount
#print axioms FrontierRL.Blocks.totalCount
example : ∀ (N : ℕ) (r w p a b : ℕ → ℝ) (T D z M Q C K H : ℝ) (_hd : 0 ≤ D) (_hn : N ≤ M) (_he : ∀ j < N, r j ≤ w j + p j + a j + b j + D) (_hw : ∑ j ∈ Finset.range N, w j ≤ 2*Q*Real.sqrt (M*(T+M*H^2))) (_hp : ∑ j ∈ Finset.range N, p j ≤ D*C*(1+Real.sqrt 2)*Real.sqrt (K*T)) (_ha : ∑ j ∈ Finset.range N, a j ≤ Real.sqrt (z*M*T)) (_hb : ∑ j ∈ Finset.range N, b j ≤ D*Real.sqrt (2*z*T)), ∑ j ∈ Finset.range N, r j ≤ 2*Q*Real.sqrt (M*(T+M*H^2)) + Real.sqrt (z*M*T) + D*C*(1+Real.sqrt 2)*Real.sqrt (K*T) + D*M + D*Real.sqrt (2*z*T) := FrontierRL.Blocks.eventRegret
#print axioms FrontierRL.Blocks.eventRegret
example : ∀ {Ω : Type} [Fintype Ω] (p r bad : Ω → ℝ) (b T : ℝ) (_hp : ∀ i, 0 ≤ p i) (_hu : ∑ i, p i = 1) (_ht : 0 ≤ T) (_hr : ∀ i, r i ≤ b+T*bad i) (_hb : ∑ i, p i*bad i ≤ 1/(T+1)), ∑ i, p i*r i ≤ b+1 := FrontierRL.Blocks.eventExpectation
#print axioms FrontierRL.Blocks.eventExpectation
example : ∀ (T : ℝ) (_h : 1 ≤ T), T/4 * ((1/(4*T))/(1-1/(4*T))) ≤ 1/12 := FrontierRL.Blocks.coinInformation
#print axioms FrontierRL.Blocks.coinInformation
example : ∀ (T p q c : ℝ) (_ht : 0 < T) (_hp : p ≤ 1/2) (_hq : (q-p)^2 ≤ c/2) (_hc : c ≤ 1/12), Real.sqrt T/16 ≤ T * (1-q) * (1/(4*Real.sqrt T)) := FrontierRL.Blocks.coinRegret
#print axioms FrontierRL.Blocks.coinRegret
example : ∀ (x y m : ℝ) (_h : x+y=m), m/2 ≤ m-x ∨ m/2 ≤ m-y := FrontierRL.Blocks.unidentifiedPayment
#print axioms FrontierRL.Blocks.unidentifiedPayment
example : ∀ (x y r : ℝ) (_h : x/16 ≤ r) (_g : y/2 ≤ r), (x+y)/18 ≤ r := FrontierRL.Blocks.maximumOfCosts
#print axioms FrontierRL.Blocks.maximumOfCosts

end FrontierRL.Blocks

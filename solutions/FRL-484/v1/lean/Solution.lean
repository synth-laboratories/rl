import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace FrontierRL.RowGame484

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

noncomputable section

-- With two states, the probability of transition to the rewarding state in
-- one row has a Beta law. Every strictly positive parameter pair is allowed.
structure Row where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b

def law (s : Row) : Measure ℝ := betaMeasure s.a s.b
instance (s : Row) : IsProbabilityMeasure (law s) := isProbabilityMeasureBeta s.ha s.hb

-- A bounded extension outside the support simplifies integration.
def x (v : ℝ) : ℝ := max 0 (min 1 v)

lemma xc : Continuous x := continuous_const.max (continuous_const.min continuous_id)
lemma x0 (v : ℝ) : 0 ≤ x v := le_max_left _ _
lemma x1 (v : ℝ) : x v ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma support (s : Row) : ∀ᵐ v ∂law s, 0 < v ∧ v < 1 ∧ x v = v := by
  have hmeas : Measurable (betaPDF s.a s.b) := (measurable_betaPDFReal _ _).ennreal_ofReal
  rw [law, betaMeasure, ae_withDensity_iff hmeas]
  filter_upwards with v hv
  have hlo : 0 < v := lt_of_not_ge (fun h => hv (betaPDF_eq_zero_of_nonpos h))
  have hhi : v < 1 := lt_of_not_ge (fun h => hv (betaPDF_eq_zero_of_one_le h))
  exact ⟨hlo,hhi,by rw [x, min_eq_right hhi.le, max_eq_right hlo.le]⟩

def m (s : Row) := s.a / (s.a + s.b)

def inc (s : Row) : Row := ⟨s.a+1,s.b,add_pos s.ha one_pos,s.hb⟩

lemma shift (s : Row) (v : ℝ) :
    (betaPDF s.a s.b v).toReal * x v =
    m s * (betaPDF (inc s).a (inc s).b v).toReal := by
  by_cases h : 0 < v ∧ v < 1
  · have hn (q : Row) : (betaPDF q.a q.b v).toReal = betaPDFReal q.a q.b v :=
      ENNReal.toReal_ofReal (betaPDFReal_pos h.1 h.2 q.ha q.hb).le
    rw [hn s, hn (inc s)]
    have hx : x v = v := by rw [x,min_eq_right h.2.le,max_eq_right h.1.le]
    have hb : beta (s.a+1) s.b = m s * beta s.a s.b := by
      unfold beta m
      rw [show s.a + 1 + s.b = s.a + s.b + 1 by ring,
          Real.Gamma_add_one s.ha.ne', Real.Gamma_add_one (add_pos s.ha s.hb).ne']
      rw [mul_assoc, mul_div_mul_comm]
    have hm : 0 < m s := div_pos s.ha (add_pos s.ha s.hb)
    simp only [betaPDFReal, if_pos h, inc, hb, hx]
    rw [show s.a + 1 - 1 = s.a - 1 + 1 by ring, Real.rpow_add h.1, Real.rpow_one]
    field_simp [hm.ne', (beta_pos s.ha s.hb).ne']
  · simp [betaPDF, betaPDFReal, h]

lemma shiftIntegral (s : Row) (f : ℝ → ℝ) :
    (∫ v, x v * f v ∂law s) = m s * ∫ v, f v ∂law (inc s) := by
  have density (q : Row) (g : ℝ → ℝ) :
      (∫ v, g v ∂law q) = ∫ v, (betaPDF q.a q.b v).toReal * g v := by
    exact integral_withDensity_eq_integral_toReal_smul
      (measurable_betaPDFReal q.a q.b).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g
  rw [density s, density (inc s), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [← mul_assoc, shift, mul_assoc]

lemma mean (s : Row) : (∫ v, x v ∂law s) = m s := by
  simpa using shiftIntegral s (fun _ => 1)

-- At stage one the state is 0 and both rewards are 0. At stage two
-- both actions pay the state bit. Later choices have no effect.
abbrev Prior := Row × Row
abbrev Policy := Set.Icc (0:ℝ) 1

def pickX : Policy := ⟨1, zero_le_one, le_rfl⟩
def pickY : Policy := ⟨0, le_rfl,zero_le_one⟩
def coin : Policy := ⟨1/2, by norm_num, by norm_num⟩

def joint (d : Prior) : Measure (ℝ × ℝ) := (law d.1).prod (law d.2)
instance (d : Prior) : IsProbabilityMeasure (joint d) := by unfold joint; infer_instance

def X (v : ℝ × ℝ) := x v.1
def Y (v : ℝ × ℝ) := x v.2
def oracle (v : ℝ × ℝ) := max (X v) (Y v)
def utility (p : Policy) (v : ℝ × ℝ) := p.val * X v + (1-p.val)*Y v
def loss (p : Policy) (d : Prior) := ∫ v, oracle v - utility p v ∂joint d

lemma oracleBest (v : ℝ × ℝ) : IsGreatest (Set.range fun p => utility p v) (oracle v) := by
  constructor
  · rcases le_total (X v) (Y v) with h|h
    · exact ⟨pickY, by simp [utility,pickY,oracle,max_eq_right h]⟩
    · exact ⟨pickX, by simp [utility,pickX,oracle,max_eq_left h]⟩
  rintro _ ⟨p,rfl⟩
  unfold utility
  have hx := mul_le_mul_of_nonneg_left (le_max_left (X v) (Y v)) p.property.1
  have hy := mul_le_mul_of_nonneg_left (le_max_right (X v) (Y v)) (sub_nonneg.mpr p.property.2)
  unfold oracle
  linarith

lemma ix (d : Prior) : Integrable X (joint d) :=
  Integrable.of_bound (xc.comp continuous_fst).aestronglyMeasurable 1
    (Eventually.of_forall fun v => by rw [X, Real.norm_of_nonneg (x0 v.1)]; exact x1 _)

lemma iy (d : Prior) : Integrable Y (joint d) :=
  Integrable.of_bound (xc.comp continuous_snd).aestronglyMeasurable 1
    (Eventually.of_forall fun v => by rw [Y, Real.norm_of_nonneg (x0 v.2)]; exact x1 _)

lemma ioracle (d : Prior) : Integrable oracle (joint d) := (ix d).sup (iy d)

lemma iu (d : Prior) (p : Policy) : Integrable (utility p) (joint d) :=
  ((ix d).const_mul p.val).add ((iy d).const_mul (1-p.val))

lemma ixprod (d : Prior) : Integrable (fun v => X v * Y v) (joint d) :=
  (Integrable.of_bound xc.aestronglyMeasurable 1
    (Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (x0 v)]; exact x1 _)).mul_prod
      (Integrable.of_bound xc.aestronglyMeasurable 1
        (Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (x0 v)]; exact x1 _))

lemma ex (d : Prior) : (∫ v, X v ∂joint d) = m d.1 := by
  simpa [joint, X, mean] using integral_prod_mul (μ := law d.1) (ν := law d.2) x (fun _ => 1)

lemma ey (d : Prior) : (∫ v, Y v ∂joint d) = m d.2 := by
  simpa [joint, Y, mean] using integral_prod_mul (μ := law d.1) (ν := law d.2) (fun _ => 1) x

lemma exy (d : Prior) : (∫ v, X v * Y v ∂joint d) = m d.1 * m d.2 := by
  simpa [joint, X, Y, mean] using integral_prod_mul (μ := law d.1) (ν := law d.2) x x

lemma expected (p : Policy) (d : Prior) : loss p d =
    (∫ v, oracle v ∂joint d) - (p.val * m d.1 + (1-p.val) * m d.2) := by
  unfold loss
  rw [integral_sub (ioracle d) (iu d p)]
  unfold utility
  rw [integral_add ((ix d).const_mul _) ((iy d).const_mul _), integral_const_mul,
    integral_const_mul, ex, ey]

lemma unionBound (d : Prior) :
    (∫ v, oracle v ∂joint d) ≤ m d.1 + m d.2 - m d.1 * m d.2 := by
  have hsum : Integrable (fun v => X v + Y v) (joint d) := (ix d).add (iy d)
  rw [← exy d, ← ex d, ← ey d, ← integral_add (ix d) (iy d),
    ← integral_sub hsum (ixprod d)]
  apply integral_mono (ioracle d) (hsum.sub (ixprod d))
  intro v
  apply max_le
  · have hn : 0 ≤ Y v := x0 v.2
    have hl : X v ≤ 1 := x1 v.1
    change _ ≤ X v + Y v - X v * Y v
    nlinarith
  · have hn : 0 ≤ X v := x0 v.1
    have hl : Y v ≤ 1 := x1 v.2
    change _ ≤ X v + Y v - X v * Y v
    nlinarith


def high : Row := ⟨5,1,by norm_num, by norm_num⟩
def low : Row := ⟨1,5,by norm_num, by norm_num⟩
instance : Nonempty Prior := ⟨(high,low)⟩
instance : Nonempty Policy := ⟨coin⟩

lemma means01 (s : Row) : 0 ≤ m s ∧ m s ≤ 1 :=
  ⟨(div_pos s.ha (add_pos s.ha s.hb)).le, (div_le_one (add_pos s.ha s.hb)).mpr
    (le_add_of_nonneg_right s.hb.le)⟩

lemma choose (d : Prior) : ∃ p : Policy, loss p d ≤ 1/4 := by
  have hu := unionBound d
  rcases le_total (m d.2) (m d.1) with h | h
  · refine ⟨pickX,?_⟩
    rw [expected]
    change _ - (1 * _ + (1-1) * _) ≤ _
    nlinarith [sq_nonneg (m d.1 - 1/2), mul_le_mul_of_nonneg_right h
      (sub_nonneg.mpr (means01 d.1).2)]
  · refine ⟨pickY,?_⟩
    rw [expected]
    change _ - (0 * _ + (1-0) * _) ≤ _
    nlinarith [sq_nonneg (m d.2 - 1/2), mul_le_mul_of_nonneg_right h
      (sub_nonneg.mpr (means01 d.2).2)]

lemma oracleX (d : Prior) : m d.1 ≤ (∫ v, oracle v ∂joint d) := by
  rw [← ex d]
  exact integral_mono (ix d) (ioracle d) (fun v => le_max_left _ _)

lemma oracleY (d : Prior) : m d.2 ≤ (∫ v, oracle v ∂joint d) := by
  rw [← ey d]
  exact integral_mono (iy d) (ioracle d) (fun v => le_max_right _ _)

lemma punish (p : Policy) : ∃ d : Prior, 1/3 ≤ loss p d := by
  rcases le_total p.val (1/2) with hp|hp
  · refine ⟨(high,low),?_⟩
    rw [expected]
    have hc := oracleX (high,low)
    norm_num [m,high,low] at hc ⊢
    linarith
  · refine ⟨(low,high),?_⟩
    rw [expected]
    have hc := oracleY (low,high)
    norm_num [m,high,low] at hc ⊢
    linarith

lemma unit (p : Policy) (d : Prior) : 0 ≤ loss p d ∧ loss p d ≤ 1 := by
  constructor
  · exact integral_nonneg fun v =>
      sub_nonneg.mpr ((oracleBest v).2 (Set.mem_range_self p))
  have hl : loss p d ≤ ∫ _v, (1:ℝ) ∂joint d := by
    apply integral_mono ((ioracle d).sub (iu d p)) (integrable_const _)
    intro v
    have ho : oracle v ≤ 1 := max_le (x1 v.1) (x1 v.2)
    have hv : 0 ≤ utility p v := add_nonneg (mul_nonneg p.property.1 (x0 v.1))
      (mul_nonneg (sub_nonneg.mpr p.property.2) (x0 v.2))
    exact (sub_le_self _ hv).trans ho
  simpa using hl

theorem strictGap :
    (⨆ d : Prior, ⨅ p : Policy, loss p d) < (⨅ p : Policy, ⨆ d : Prior, loss p d) := by
  have lhs : (⨆ d : Prior, ⨅ p : Policy, loss p d) ≤ 1/4 := by
    apply ciSup_le
    intro d
    obtain ⟨p,hp⟩ := choose d
    exact le_trans (ciInf_le (show BddBelow (Set.range (fun q => loss q d)) from
      ⟨0,by rintro _ ⟨q,rfl⟩; exact (unit q d).1⟩) p) hp
  have rhs : 1/3 ≤ (⨅ p : Policy, ⨆ d : Prior, loss p d) := by
    apply le_ciInf
    intro p
    obtain ⟨d,hd⟩ := punish p
    exact hd.trans (le_ciSup (show BddAbove (Set.range (loss p)) from
      ⟨1,by rintro _ ⟨q,rfl⟩; exact (unit p q).2⟩) d)
  exact lt_of_le_of_lt lhs (lt_of_lt_of_le (by norm_num) rhs)


-- Exact values. A lower bound for the maximum only needs one second moment.
lemma oracleLower (d : Prior) :
    m d.2 - m d.1 * m d.2 + m d.1 * m (inc d.1) ≤ (∫ v, oracle v ∂joint d) := by
  have hxx : (∫ v, X v * X v ∂joint d) = m d.1 * m (inc d.1) := by
    simpa [joint,X,shiftIntegral,mean] using
      integral_prod_mul (μ := law d.1) (ν := law d.2) (fun u => x u * x u) (fun _ => 1)
  have hi : Integrable (fun v => X v * X v) (joint d) :=
    Integrable.of_bound ((xc.comp continuous_fst).mul
      (xc.comp continuous_fst)).aestronglyMeasurable 1 (Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (mul_self_nonneg (X v))]
        have hx : 0 ≤ X v := x0 v.1
        have hy : X v ≤ 1 := x1 v.1
        nlinarith)
  have hs : Integrable (fun v => Y v - X v * Y v) (joint d) := (iy d).sub (ixprod d)
  rw [← hxx, ← exy d, ← ey d, ← integral_sub (iy d) (ixprod d), ← integral_add hs hi]
  apply integral_mono (hs.add hi) (ioracle d)
  intro v
  change Y v - X v * Y v + X v * X v ≤ max (X v) (Y v)
  have hx : 0 ≤ X v := x0 v.1
  have hy : X v ≤ 1 := x1 v.1
  rcases le_total (X v) (Y v) with h|h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

lemma ib (d : Prior) : BddBelow (Set.range fun p => loss p d) :=
  ⟨0,by rintro _ ⟨q,rfl⟩; exact (unit q d).1⟩
lemma sb (p : Policy) : BddAbove (Set.range (loss p)) :=
  ⟨1,by rintro _ ⟨q,rfl⟩; exact (unit p q).2⟩

lemma outerSupBdd : BddAbove (Set.range fun d => ⨅ p, loss p d) := by
  refine ⟨1,?_⟩
  rintro _ ⟨d,rfl⟩
  exact (ciInf_le (ib d) coin).trans (unit coin d).2

lemma outerInfBdd : BddBelow (Set.range fun p => ⨆ d, loss p d) := by
  refine ⟨0,?_⟩
  rintro _ ⟨p,rfl⟩
  exact (unit p (high,low)).1.trans (le_ciSup (sb p) (high,low))

theorem bayesValue : (⨆ d : Prior, ⨅ p : Policy, loss p d) = 1/4 := by
  apply le_antisymm
  · apply ciSup_le
    intro d
    obtain ⟨p,hp⟩ := choose d
    exact (ciInf_le (ib d) p).trans hp
  let v := ⨆ d : Prior, ⨅ p : Policy, loss p d
  change (1:ℝ)/4 ≤ v
  by_contra! h
  let t := 1/4 - v
  have ht : 0 < t := sub_pos.mpr h
  let s : Row := ⟨t,t,ht,ht⟩
  have hm : m s = 1/2 := by simp only [s,m]; field_simp; ring
  have hm' : 1 - t ≤ m (inc s) := by
    dsimp [s,inc,m]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hv : (⨅ p, loss p (s,s)) ≤ v := le_ciSup outerSupBdd (s,s)
  have hl : 1/4 - t/2 ≤ ⨅ p, loss p (s,s) := by
    apply le_ciInf
    intro p
    rw [expected]
    have lower := oracleLower (s,s)
    simp only [hm] at lower ⊢
    linarith
  linarith [show t = 1/4-v from rfl]

lemma coinBound (d : Prior) : loss coin d ≤ 1/2 := by
  have hl : loss coin d ≤ ∫ _v, (1:ℝ)/2 ∂joint d := by
    apply integral_mono ((ioracle d).sub (iu d coin)) (integrable_const _)
    intro v
    have hx : 0 ≤ X v := x0 v.1
    have hy : 0 ≤ Y v := x0 v.2
    have hx' : X v ≤ 1 := x1 v.1
    have hy' : Y v ≤ 1 := x1 v.2
    change max (X v) (Y v) - (1/2 * X v + (1-1/2)*Y v) ≤ 1/2
    rcases le_total (X v) (Y v) with h|h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  simpa using hl

theorem robustValue : (⨅ p : Policy, ⨆ d : Prior, loss p d) = 1/2 := by
  apply le_antisymm
  · exact (ciInf_le outerInfBdd coin).trans (ciSup_le coinBound)
  apply le_ciInf
  intro p
  let v := ⨆ d, loss p d
  change (1:ℝ)/2 ≤ v
  have hv : 0 ≤ v := (unit p (high,low)).1.trans (le_ciSup (sb p) (high,low))
  by_contra! h
  let t := (1/2-v)/2
  have ht : 0 < t := by unfold t; linarith
  have ht' : 0 < 1 - t := by unfold t; linarith
  let a : Row := ⟨1-t,t,ht',ht⟩
  let b : Row := ⟨t,1-t,ht,ht'⟩
  have ha : m a = 1-t := by simp [a,m]
  have hb : m b = t := by dsimp [b,m]; rw [show t+(1-t)=1 by ring,div_one]
  have h₁ : loss p (a,b) ≤ v := le_ciSup (sb p) (a,b)
  have h₂ : loss p (b,a) ≤ v := le_ciSup (sb p) (b,a)
  rw [expected] at h₁ h₂
  have u₁ := oracleX (a,b)
  have u₂ := oracleY (b,a)
  simp only [ha,hb] at h₁ h₂ u₁ u₂
  linarith [show t = (1/2-v)/2 from rfl]

end

end FrontierRL.RowGame484

open FrontierRL.RowGame484

example : ∀ s : Row, (∫ v, x v ∂law s) = m s := FrontierRL.RowGame484.mean
#print axioms FrontierRL.RowGame484.mean

example : ∀ v : ℝ × ℝ, IsGreatest (Set.range fun p => utility p v) (oracle v) := FrontierRL.RowGame484.oracleBest
#print axioms FrontierRL.RowGame484.oracleBest

example : (⨆ d : Prior, ⨅ p : Policy, loss p d) < (⨅ p : Policy, ⨆ d : Prior, loss p d) := FrontierRL.RowGame484.strictGap
#print axioms FrontierRL.RowGame484.strictGap

example : (⨆ d : Prior, ⨅ p : Policy, loss p d) = 1/4 := FrontierRL.RowGame484.bayesValue
#print axioms FrontierRL.RowGame484.bayesValue

example : (⨅ p : Policy, ⨆ d : Prior, loss p d) = 1/2 := FrontierRL.RowGame484.robustValue
#print axioms FrontierRL.RowGame484.robustValue

namespace FrontierRL.RowGame484
open MeasureTheory
noncomputable section

-- false and true denote states 0 and 1. The initial state is false.
-- In each row true is the modeled success event; its complement is failure.
abbrev World := (ℝ × ℝ) × (ℝ × ℝ)
abbrev FullPrior := Prior × Prior

def worlds (d : FullPrior) := (joint d.1).prod (joint d.2)
instance (d : FullPrior) : IsProbabilityMeasure (worlds d) := by unfold worlds; infer_instance

def transition (k : World) (s a : Bool) : Policy :=
  let pair := if s then k.2 else k.1
  let y := if a then pair.1 else pair.2
  ⟨x y,x0 y,x1 y⟩

def reward (s _a : Bool) : ℝ := if s then 1 else 0

def avg (p : Policy) (f : Bool → ℝ) := p.val*f true + (1-p.val)*f false

lemma avg_const (p : Policy) (c : ℝ) : avg p (fun _ => c) = c := by unfold avg; ring

-- The first action, followed by a conditional choice indexed by every
-- possible first action and observed next state. The first reward is fixed.
structure Plan where
  first : Policy
  later : Bool → Bool → Policy

def execute (π : Plan) (k : World) :=
  avg π.first (fun a => avg (transition k false a) (fun s =>
    avg (π.later a s) (fun b => avg (transition k s b) (fun _ =>
      reward false a + reward s b))))

def informed (k : World) := ⨆ π, execute π k
def bayesLoss (π : Plan) (d : FullPrior) :=
  ∫ k, informed k - execute π k ∂worlds d

theorem history (π : Plan) (k : World) : execute π k = utility π.first k.1 := by
  unfold execute
  simp only [reward,Bool.false_eq_true,if_false,zero_add,avg_const]
  simp [avg,utility,transition,X,Y]

lemma every_policy : Function.Surjective Plan.first :=
  fun p => ⟨⟨p, fun _ _ => coin⟩,rfl⟩

theorem informed_value (k : World) :
    IsGreatest (Set.range fun π => execute π k) (oracle k.1) := by
  have he : Set.range (fun π => execute π k) = Set.range (fun p => utility p k.1) := by
    ext v
    constructor
    · rintro ⟨π,rfl⟩; exact ⟨π.first,(history π k).symm⟩
    · rintro ⟨p,rfl⟩
      obtain ⟨π,rfl⟩ := every_policy p
      exact ⟨π,history π k⟩
  rw [he]
  exact oracleBest k.1

theorem four_rows (π : Plan) (d : FullPrior) : bayesLoss π d = loss π.first d.1 := by
  have he (k : World) : informed k = oracle k.1 := (informed_value k).csSup_eq
  simpa [bayesLoss,worlds,he,history,loss] using integral_prod_mul (μ:=joint d.1) (ν:=joint d.2)
      (fun k => oracle k-utility π.first k) (fun _ => (1:ℝ))

lemma reduce_inf {A C : Type} {f : A → C} (hs : Function.Surjective f) (g : C → ℝ) :
    (⨅ x : A, g (f x)) = ⨅ y : C, g y := by
  have he : Set.range (fun x => g (f x)) = Set.range g := by
    ext r
    exact ⟨fun ⟨x,h⟩ => ⟨f x,h⟩,fun ⟨y,h⟩ => by obtain ⟨x,rfl⟩ := hs y; exact ⟨x,h⟩⟩
  exact congrArg sInf he

lemma reduce_sup {A C : Type} {f : A → C} (hs : Function.Surjective f) (g : C → ℝ) :
    (⨆ x : A, g (f x)) = ⨆ y : C, g y := by
  have he : Set.range (fun x => g (f x)) = Set.range g := by
    ext r
    exact ⟨fun ⟨x,h⟩ => ⟨f x,h⟩,fun ⟨y,h⟩ => by obtain ⟨x,rfl⟩ := hs y; exact ⟨x,h⟩⟩
  exact congrArg sSup he

theorem game :
    (⨆ d : FullPrior, ⨅ π : Plan, bayesLoss π d) = 1/4 ∧
    (⨅ π : Plan, ⨆ d : FullPrior, bayesLoss π d) = 1/2 := by
  have hh : Function.Surjective (Prod.fst : FullPrior → Prior) :=
    fun d => ⟨(d,d),rfl⟩
  simp only [four_rows]
  constructor
  · simp_rw [fun d : FullPrior => reduce_inf every_policy (fun p => loss p d.1)]
    exact (reduce_sup hh (fun d => ⨅ p, loss p d)).trans bayesValue
  · simp_rw [fun π : Plan => reduce_sup hh (loss π.first)]
    exact (reduce_inf every_policy (fun p => ⨆ d, loss p d)).trans robustValue


end


example : ∀ (π : Plan) (k : World), execute π k = utility π.first k.1 := FrontierRL.RowGame484.history
#print axioms FrontierRL.RowGame484.history
example : ∀ k : World, IsGreatest (Set.range fun π => execute π k) (oracle k.1) := FrontierRL.RowGame484.informed_value
#print axioms FrontierRL.RowGame484.informed_value
example : ∀ (π : Plan) (d : FullPrior), bayesLoss π d = loss π.first d.1 := FrontierRL.RowGame484.four_rows
#print axioms FrontierRL.RowGame484.four_rows
example : (⨆ d : FullPrior, ⨅ π : Plan, bayesLoss π d) = 1/4 ∧ (⨅ π : Plan, ⨆ d : FullPrior, bayesLoss π d) = 1/2 := FrontierRL.RowGame484.game
#print axioms FrontierRL.RowGame484.game

end FrontierRL.RowGame484

namespace FrontierRL.RowGame484.Box

open Finset
noncomputable section

variable {ι : Type} [Fintype ι]

def avg (p f : ι → ℝ) := ∑ i, p i * f i

def Prob (p : ι → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

lemma average {p : ι → ℝ} (hp : Prob p) (a : ℝ) :
    avg p (fun _ => a) = a := by
  rw [avg,← sum_mul,hp.2,one_mul]

lemma agree {p f : ι → ℝ} (hp : Prob p) {a : ℝ} (bound : ∀ j, f j ≤ a)
    (eq : a ≤ avg p f) {i : ι} (hi : 0 < p i) : f i = a := by
  by_contra h
  have hh : avg p f < avg p (fun _ => a) := by
    refine sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (bound j) (hp.1 j)) ?_
    exact ⟨i,mem_univ _,mul_lt_mul_of_pos_left ((bound i).lt_of_ne h) hi⟩
  rw [average hp] at hh
  exact (not_lt.mpr eq) hh

lemma av_le {p f : ι → ℝ} (hp : Prob p) {a : ℝ} (bound : ∀ j, f j ≤ a) :
    avg p f ≤ a := by
  apply le_trans _ (average hp a).le
  exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (bound j) (hp.1 j))

lemma av_ge {p f : ι → ℝ} (hp : Prob p) {a : ℝ} (bound : ∀ j, a ≤ f j) :
    a ≤ avg p f := by
  apply le_trans (average hp a).ge
  exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (bound j) (hp.1 j))

def cube (ι : Type) := Set.Icc (0 : ι → ℝ) 1

def w (q : ι → ℝ) (ω : ι → Bool) := ∏ i, if ω i then q i else 1-q i

variable [DecidableEq ι]

theorem weights {q : ι → ℝ} (hq : q ∈ cube ι) : Prob (w q) := by
  constructor
  · intro ω
    apply prod_nonneg
    intro i _
    split
    · exact hq.1 i
    · exact sub_nonneg.mpr (hq.2 i)
  · unfold w
    rw [← Fintype.prod_sum (κ:=fun _ => Bool) (fun i a => if a then q i else 1-q i)]
    simp

variable [Nonempty ι]

def peak {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :=
  univ.sup' univ_nonempty f

lemma top {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (j : α) : f j ≤ peak f :=
  le_sup' f (mem_univ j)

lemma attains {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) : ∃ j, peak f = f j := by
  obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' univ_nonempty f
  exact ⟨j,hj⟩

structure Intervals (ι : Type) where
  l : ι → ℝ
  u : ι → ℝ
  wide : ∀ j, l j < u j

variable (G : Intervals ι)

def returns (ω : ι → Bool) (j : ι) := if ω j then G.u j else G.l j

def difference (p : ι → ℝ) (ω : ι → Bool) :=
  peak (returns G ω) - avg p (returns G ω)

def worst (p : ι → ℝ) := peak (difference G p)

def means (q : ι → ℝ) (i : ι) := avg (w q) (fun ω => returns G ω i)

def first (q : ι → ℝ) :=
  avg (w q) (fun ω => peak (returns G ω)) - peak (means G q)

theorem transfer (p q : ι → ℝ) :
    avg (w q) (difference G p) =
      avg (w q) (fun ω => peak (returns G ω)) - avg p (means G q) := by
  simp only [avg,difference,means,mul_sub,sum_sub_distrib,Finset.mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun ω _ => mul_left_comm _ _ _))

theorem weak {p q : ι → ℝ} (hp : Prob p) (hq : q ∈ cube ι) : first G q ≤ worst G p := by
  have h : avg (w q) (difference G p) ≤ worst G p :=
    av_le (weights hq) (top (difference G p))
  rw [transfer] at h
  exact le_trans (sub_le_sub_left (av_le hp (top (means G q))) _) h

def solo (j : ι) (i : ι) := decide (i = j)

omit [DecidableEq ι] [Nonempty ι] in
lemma payoff (p : ι → ℝ) (hp : Prob p) (ω : ι → Bool) (j : ι) :
    avg p (fun i => returns G ω j - returns G ω i) =
      returns G ω j - avg p (returns G ω) := by
  simp only [avg,mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul]

omit [Fintype ι] [Nonempty ι] in
lemma better (ω : ι → Bool) (j i : ι) :
    returns G ω j - returns G ω i ≤ returns G (solo j) j - returns G (solo j) i := by
  by_cases hij : i=j
  · subst i; simp
  simp only [returns,solo,decide_eq_true_eq,↓reduceIte,hij]
  split <;> split <;> linarith [G.wide i,G.wide j]

lemma sharp {p : ι → ℝ} (hp : Prob p) (ω : ι → Bool) (j : ι)
    (ht : peak (returns G ω) = returns G ω j) (he : difference G p ω = worst G p)
    {i : ι} (hi : 0 < p i) (hne : i ≠ j) : returns G ω j = G.u j ∧ returns G ω i = G.l i := by
  have h :
      returns G ω j - returns G ω i = returns G (solo j) j - returns G (solo j) i := by
    by_contra hh
    have hs : avg p (fun a => returns G ω j - returns G ω a) <
        avg p (fun a => returns G (solo j) j - returns G (solo j) a) := by
      refine sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (better G ω j a) (hp.1 a)) ?_
      exact ⟨i,mem_univ _,mul_lt_mul_of_pos_left ((better G ω j i).lt_of_ne hh) hi⟩
    rw [payoff G p hp,payoff G p hp,← ht] at hs
    have h0 := top (difference G p) (solo j)
    unfold worst at he
    unfold difference at he h0
    linarith [top (returns G (solo j)) j]
  simp only [returns,solo,decide_eq_true_eq,↓reduceIte,hne] at h ⊢
  split_ifs at h ⊢ <;> constructor <;> linarith [G.wide i,G.wide j]

omit [DecidableEq ι] in
lemma other {p : ι → ℝ} (hp : Prob p) (ω : ι → Bool) (j : ι)
    (ht : peak (returns G ω) = returns G ω j) (he : 0 < difference G p ω) :
    ∃ i, 0 < p i ∧ i ≠ j := by
  by_contra! hn
  have h : avg p (returns G ω) = avg p (fun _ => returns G ω j) := by
    apply sum_congr rfl
    intro i _
    rcases (hp.1 i).eq_or_lt with h|h
    · simp [← h]
    · rw [hn i h]
  rw [average hp] at h
  rw [difference,h,ht,sub_self] at he
  exact (lt_irrefl _) he


def high (q : ι → ℝ) (i : ι) := decide (0 < q i)
def low (q : ι → ℝ) (i : ι) := decide (q i = 1)

omit [DecidableEq ι] [Nonempty ι] in
lemma high_pos {q : ι → ℝ} (hq : q ∈ cube ι) : 0 < w q (high q) := by
  apply prod_pos
  intro i _
  simp only [high,decide_eq_true_eq]
  split
  · assumption
  · have h : 0 ≤ q i := hq.1 i
    linarith

omit [DecidableEq ι] [Nonempty ι] in
lemma low_pos {q : ι → ℝ} (hq : q ∈ cube ι) : 0 < w q (low q) := by
  apply prod_pos
  intro i _
  simp only [low,decide_eq_true_eq]
  split
  · linarith
  · have h : q i ≤ 1 := hq.2 i
    exact sub_pos.mpr (h.lt_of_ne (by assumption))

omit [DecidableEq ι] [Nonempty ι] in
lemma supported {q : ι → ℝ} (hq : q ∈ cube ι) (ω : ι → Bool) (h : 0 < w q ω)
    (i : ι) : returns G (low q) i ≤ returns G ω i ∧ returns G ω i ≤ returns G (high q) i := by
  have hw : (if ω i then q i else 1-q i) ≠ 0 := by
    intro he
    exact h.ne' (prod_eq_zero (mem_univ i) he)
  have hu : q i ≤ 1 := hq.2 i
  have hl : 0 ≤ q i := hq.1 i
  simp only [returns,low,high,decide_eq_true_eq]
  split_ifs at * <;> constructor <;> first | exact (G.wide i).le | exact le_rfl | exfalso; apply hw; linarith

omit [Nonempty ι] in
lemma support_mean {q : ι → ℝ} (hq : q ∈ cube ι) (i : ι) :
    returns G (low q) i ≤ means G q i ∧ means G q i ≤ returns G (high q) i := by
  have hp := weights hq
  constructor
  · apply le_trans (average hp _).ge
    apply sum_le_sum
    intro ω _
    rcases (hp.1 ω).eq_or_lt with h|h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left (supported G hq ω h i).1 h.le
  · apply le_trans _ (average hp _).le
    apply sum_le_sum
    intro ω _
    rcases (hp.1 ω).eq_or_lt with h|h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left (supported G hq ω h i).2 h.le

theorem strict {p q : ι → ℝ} (hp : Prob p) (hq : q ∈ cube ι)
    (hR : 0 < worst G p) : first G q < worst G p := by
  by_contra! hn
  have hh := av_le (weights hq) (top (difference G p))
  have ho := av_le hp (top (means G q))
  have hc : worst G p ≤ avg (w q) (difference G p) := by
    rw [transfer]
    unfold first at hn
    exact hn.trans (sub_le_sub_left ho _)
  have hd : peak (means G q) ≤ avg p (means G q) := by
    rw [transfer] at hh
    unfold first worst at hn
    linarith
  have hw (ω : ι → Bool) (h : 0 < w q ω) : difference G p ω = worst G p :=
    agree (weights hq) (top (difference G p)) hc h
  have hh' := hw _ (high_pos hq)
  obtain ⟨j,hj⟩ := attains (returns G (high q))
  obtain ⟨i,hi,hne⟩ := other G hp _ j hj (hh'.symm ▸ hR)
  have ht := (sharp G hp _ j hj hh' hi hne).2
  have he := agree hp (top (means G q)) hd hi
  have hm := support_mean G hq i
  have ha : peak (returns G (low q)) ≤ G.l i := by
    apply sup'_le
    intro a _
    exact (support_mean G hq a).1.trans ((top (means G q) a).trans
      (he.ge.trans (hm.2.trans ht.le)))
  have hl : G.l i ≤ returns G (low q) i := by unfold returns; split; exact (G.wide i).le; exact le_rfl
  have hpeak := le_antisymm (ha.trans hl) (top (returns G (low q)) i)
  have hl' := hw _ (low_pos hq)
  obtain ⟨k,hk,hnk⟩ := other G hp _ i hpeak (hl'.symm ▸ hR)
  exact (G.wide i).not_ge ((sharp G hp _ i hpeak hl' hk hnk).1.ge.trans (hpeak.ge.trans ha))


def pure (a i : ι) : ℝ := if i=a then 1 else 0

omit [Nonempty ι] in
lemma pure_ok (a : ι) : Prob (pure a) := by
  constructor
  · intro i; unfold pure; split <;> norm_num
  · simp [pure]

omit [Nonempty ι] in
lemma pure_pay (a : ι) (f : ι → ℝ) : avg (pure a) f = f a := by
  simp [avg,pure,ite_mul]

def HasBest := ∃ i, ∀ j, j ≠ i → G.u j ≤ G.l i

omit [DecidableEq ι] in
lemma nonnegative {p : ι → ℝ} (hp : Prob p) (ω : ι → Bool) : 0 ≤ difference G p ω :=
  sub_nonneg.mpr (av_le hp (top (returns G ω)))

lemma positive (ha : ¬ HasBest G) {p : ι → ℝ} (hp : Prob p) : 0 < worst G p := by
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (hp.2 ▸ one_ne_zero :
      ∑ a, p a ≠ 0)
  unfold HasBest at ha
  push Not at ha
  obtain ⟨j,hij,hj⟩ := ha i
  have hl : returns G (solo j) i < peak (returns G (solo j)) := by
    refine lt_of_lt_of_le ?_ (top _ j)
    simpa [solo,returns,Ne.symm hij] using hj
  apply lt_of_lt_of_le _ (top (difference G p) (solo j))
  rw [difference, sub_pos]
  by_contra! h
  exact hl.ne (agree hp (top _) h ((hp.1 i).lt_of_ne (Ne.symm hi)))

lemma vanishes (ha : HasBest G) : ∃ p, Prob p ∧ worst G p = 0 := by
  obtain ⟨i,hi⟩ := ha
  refine ⟨pure i, pure_ok i, le_antisymm ?_ ?_⟩
  · refine Finset.sup'_le univ_nonempty (difference G (pure i)) ?_
    intro ω _
    rw [difference,pure_pay,sub_nonpos]
    refine Finset.sup'_le univ_nonempty (returns G ω) ?_
    intro j _
    by_cases h : j=i
    · rw [h]
    · unfold returns
      split <;> split <;> linarith [G.wide j,hi j h,G.wide i]
  · exact le_trans (nonnegative G (pure_ok i) (solo i)) (top _ _)

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
lemma continuous_peak {α : Type} [Fintype α] [Nonempty α] (f : α → (ι → ℝ) → ℝ)
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x => peak (fun i => f i x)) := by
  have h := Continuous.finset_sup' (f:=f) univ_nonempty (fun i _ => hf i)
  change Continuous (fun x => univ.sup' univ_nonempty f x) at h
  simpa only [Finset.sup'_apply,peak] using h

lemma first_continuous : Continuous (first G) := by
  have hw (ω : ι → Bool) : Continuous (fun q => w q ω) := by
    unfold w
    apply continuous_finset_prod
    intro i _
    by_cases h : ω i
    · simpa only [h,↓reduceIte] using (continuous_apply (A:=fun _ : ι => ℝ) i)
    · simpa only [h,↓reduceIte] using
        (continuous_const (y:=(1:ℝ))).sub (continuous_apply (A:=fun _ : ι => ℝ) i)
  apply Continuous.sub
  · apply continuous_finset_sum
    exact fun ω _ => (hw ω).mul continuous_const
  · apply continuous_peak (fun i q => means G q i)
    intro i
    apply continuous_finset_sum
    exact fun ω _ => (hw ω).mul continuous_const

lemma worst_continuous : Continuous (worst G) := by
  apply continuous_peak (fun ω p => difference G p ω)
  intro ω
  apply continuous_const.sub
  apply continuous_finset_sum
  exact fun i _ => (continuous_apply _).mul continuous_const

omit [DecidableEq ι] [Nonempty ι] in
lemma closed_simplex : IsCompact {p : ι → ℝ | Prob p} := by
  have he : {p : ι → ℝ | Prob p} = cube ι ∩ {p | ∑ i, p i = (1:ℝ)} := by
    ext p
    constructor
    · intro hp
      change Prob p at hp
      refine ⟨⟨hp.1,fun i => ?_⟩, hp.2⟩
      exact (single_le_sum (fun j _ => hp.1 j) (mem_univ i)).trans hp.2.le
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [he]
  apply isCompact_Icc.inter_right
  exact isClosed_eq (continuous_finset_sum univ (fun i _ => continuous_apply i)) continuous_const

def priorValue := sSup (first G '' cube ι)
def policyValue := sInf (worst G '' {p | Prob p})

theorem attain :
    ∃ p q, Prob p ∧ q ∈ cube ι ∧ policyValue G = worst G p ∧ priorValue G = first G q := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  obtain ⟨p,hp,hmin⟩ := closed_simplex.exists_isMinOn ⟨pure i,pure_ok _⟩
    (worst_continuous G).continuousOn
  have h : (cube ι).Nonempty := Set.nonempty_Icc.mpr (fun _ => zero_le_one)
  obtain ⟨q,hq,hmax⟩ := isCompact_Icc.exists_isMaxOn h (first_continuous G).continuousOn
  refine ⟨p,q,hp,hq,IsLeast.csInf_eq ⟨⟨p,hp,rfl⟩,?_⟩,IsGreatest.csSup_eq ⟨⟨q,hq,rfl⟩,?_⟩⟩
  · rintro _ ⟨p',h',rfl⟩; exact hmin h'
  · rintro _ ⟨q',h',rfl⟩; exact hmax h'

theorem classification : priorValue G < policyValue G ↔ ¬HasBest G := by
  obtain ⟨p,q,hp,hq,he,hf⟩ := attain G
  constructor
  · intro hh ha
    obtain ⟨v,hv,hz⟩ := vanishes G ha
    have h1 : policyValue G ≤ 0 := by
      rw [← hz]
      exact csInf_le ((closed_simplex.image (worst_continuous G)).bddBelow) ⟨v,hv,rfl⟩
    have h2 : 0 ≤ priorValue G := by
      rw [hf,first,sub_nonneg]
      apply sup'_le
      intro i _
      exact sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left
        (top (returns G ω) i) ((weights hq).1 ω))
    linarith
  · intro ha
    rw [he,hf]
    exact strict G hp hq (positive G ha hp)

theorem equality : priorValue G = policyValue G ↔ HasBest G := by
  obtain ⟨p,q,hp,hq,he,hf⟩ := attain G
  have h : priorValue G ≤ policyValue G := by rw [he,hf]; exact weak G hp hq
  rw [← not_iff_not,← (classification G)]
  exact ⟨h.lt_of_ne, ne_of_lt⟩

end


example : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℝ}, q ∈ cube ι → Prob (w q) := FrontierRL.RowGame484.Box.weights
#print axioms FrontierRL.RowGame484.Box.weights
example : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (G : Intervals ι), ∀ p q : ι → ℝ, avg (w q) (difference G p) = avg (w q) (fun ω => peak (returns G ω)) - avg p (means G q) := FrontierRL.RowGame484.Box.transfer
#print axioms FrontierRL.RowGame484.Box.transfer
example : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (G : Intervals ι), ∀ {p q : ι → ℝ}, Prob p → q ∈ cube ι → 0 < worst G p → first G q < worst G p := FrontierRL.RowGame484.Box.strict
#print axioms FrontierRL.RowGame484.Box.strict
example : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (G : Intervals ι), ∃ p q, Prob p ∧ q ∈ cube ι ∧ policyValue G = worst G p ∧ priorValue G = first G q := FrontierRL.RowGame484.Box.attain
#print axioms FrontierRL.RowGame484.Box.attain
example : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (G : Intervals ι), priorValue G < policyValue G ↔ ¬HasBest G := FrontierRL.RowGame484.Box.classification
#print axioms FrontierRL.RowGame484.Box.classification
example : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (G : Intervals ι), priorValue G = policyValue G ↔ HasBest G := FrontierRL.RowGame484.Box.equality
#print axioms FrontierRL.RowGame484.Box.equality

end FrontierRL.RowGame484.Box

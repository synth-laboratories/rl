import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

/-!
# A predictable test for sequential calibration

The arithmetic below uses rows indexed by the exponent of c, and entries
indexed by the exponent of d. Zero padding is permitted. The integer tables
for g, h, f and p use the same denominator. The Gaussian functional is the
finite moment rule in the paper. The reduction from the online game and the
continuous Gaussian energy limits are given in the paper.
-/

open Finset Filter Topology
open scoped BigOperators RealInnerProductSpace
namespace CalibrationMemory
noncomputable section

abbrev Row := List ℤ
abbrev Table := List Row

def plus {α : Type} (op : α → α → α) : List α → List α → List α
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => op x y :: plus op xs ys

def sumRow : Row → Row → Row := plus (· + ·)
def sumTable : Table → Table → Table := plus sumRow

def stretch (a : ℤ) (v : Row) : Row := v.map (a * ·)
def scale (a : ℤ) (P : Table) : Table := P.map (stretch a)

def mulRow : Row → Row → Row
  | [], _ => []
  | a :: x, y => sumRow (stretch a y) (0 :: mulRow x y)

def mulTable : Table → Table → Table
  | [], _ => []
  | x :: xs, Y => sumTable (Y.map (mulRow x)) ([] :: mulTable xs Y)

def diffRow (x : Row) : Row :=
  x.tail.zipIdx.map (fun v => ((v.2+1 : ℕ) : ℤ) * v.1)

def dc (X : Table) : Table :=
  X.tail.zipIdx.map (fun v => stretch ((v.2+1 : ℕ) : ℤ) v.1)

def dd (X : Table) : Table := X.map diffRow

def square (X : Table) := mulTable X X

def gradSquare (X : Table) := sumTable (square (dc X)) (square (dd X))

def rowAt (d : ℝ) : Row → ℝ
  | [] => 0
  | a :: rest => (a : ℝ) + d * rowAt d rest

def atPoint (c d : ℝ) : Table → ℝ
  | [] => 0
  | x :: rows => rowAt d x + c * atPoint c d rows

lemma row_sum (d : ℝ) (X Y : Row) :
    rowAt d (sumRow X Y) = rowAt d X + rowAt d Y := by
  unfold sumRow
  induction X generalizing Y with
  | nil => simp [plus, rowAt]
  | cons a x ih =>
    cases Y with
    | nil => simp [plus, rowAt]
    | cons b y =>
      simp only [plus, rowAt, Int.cast_add, ih]
      ring

lemma table_sum (c d : ℝ) (X Y : Table) :
    atPoint c d (sumTable X Y) = atPoint c d X + atPoint c d Y := by
  unfold sumTable
  induction X generalizing Y with
  | nil => simp [plus, atPoint]
  | cons a x ih =>
    cases Y with
    | nil => simp [plus, atPoint]
    | cons b y =>
      simp only [plus, atPoint, row_sum, ih]
      ring

lemma row_scale (d : ℝ) (a : ℤ) (x : Row) :
    rowAt d (stretch a x) = a * rowAt d x := by
  induction x with
  | nil => simp [stretch, rowAt]
  | cons b y ih =>
    rw [show stretch a (b :: y) = a*b :: stretch a y from rfl, rowAt, rowAt, ih]
    push_cast
    ring

lemma table_scale (c d : ℝ) (a : ℤ) (X : Table) :
    atPoint c d (scale a X) = a * atPoint c d X := by
  induction X with
  | nil => simp [scale, atPoint]
  | cons b y ih =>
    rw [show scale a (b :: y) = stretch a b :: scale a y from rfl,
      atPoint, atPoint, row_scale, ih]
    ring

lemma row_product (d : ℝ) (X Y : Row) :
    rowAt d (mulRow X Y) = rowAt d X * rowAt d Y := by
  induction X with
  | nil => simp [mulRow, rowAt]
  | cons b y ih =>
    rw [mulRow, row_sum, row_scale, rowAt, rowAt, ih]
    push_cast
    ring

lemma along_d (c d : ℝ) (x : Row) (Y : Table) :
    atPoint c d (Y.map (mulRow x)) = rowAt d x * atPoint c d Y := by
  induction Y with
  | nil => simp [atPoint]
  | cons b y ih =>
    rw [List.map_cons, atPoint, row_product, ih, atPoint]
    ring

def convolution_stmt : Prop := ∀ (c d : ℝ) (X Y : Table),
  atPoint c d (mulTable X Y) = atPoint c d X * atPoint c d Y

theorem convolution : convolution_stmt := by
  intro c d X Y
  induction X with
  | nil => simp [mulTable, atPoint]
  | cons x xs ih =>
    rw [mulTable, table_sum, along_d, atPoint, atPoint, rowAt, ih]
    ring

def denominator : ℤ := 100000000
def rateScale : ℤ := 702464
def coord : Table := [[0,-1],[1]]

def trial : Table :=
  [[0,100000000,1237350,3083570,-1197980,153240],
   [0,-12844890,1535950,683290,-177100],
   [0,-1862910,218100,40890],
   [0,17740,-61900],
   [0,28580]]

def current : Table :=
  [[-85010316,62192901,-15733830,1075489,299352,-47011],
   [-62192901,31467660,-3226467,-1197408,235055],
   [-15733830,3226467,1796112,-470110],
   [-1075489,-1197408,470110],
   [299352,-235055],
   [47011]]

def slow : Table :=
  [[0,-34501654,4872853,741574,-58117,-22519],
   [34501654,-9745706,-2224722,232468,112595],
   [4872853,2224722,-348702,-225190],
   [-741574,232468,225190],
   [-58117,-112595],
   [22519]]

def fast : Table :=
  [[0,-347490789,176918247,-22454436,-4329627,904122],
   [347490789,-353836494,67363308,17318508,-4520610],
   [176918247,-67363308,-25977762,9041220],
   [22454436,17318508,-9041220],
   [-4329627,4520610],
   [-904122]]

def testA : Table :=
  [[-12280193,-453539,-12995770,7006053,-2272437,416171,-32463],
   [18772530,-125673,-1269900,511734,-111370,11828],
   [867365,41575,65977,-44850,3068],
   [-58207,6436,25250,-1303],
   [-10210,-5097,-861],
   [1560,101],
   [-21]]

def testB : Table :=
  [[-6495358,-4393231,-20274305,17866128,-7602021,1594250,-132069],
   [21505833,-3701933,-5576056,4523033,-1205644,113427],
   [4884921,-993118,-1396471,484587,-33893],
   [715510,320938,-148659,-16171],
   [-99817,97324,6109],
   [-23640,-191],
   [47]]

def chargeA : Table :=
  [[0,-477778,-57242751,28511849,-10153925,2031285,-167722],
   [81063684,182979,5663035,-2087189,443024,-52743],
   [-4077888,-229611,-556960,374386,-34544],
   [337996,-28716,-165386,8834],
   [58402,30930,8232],
   [-11874,-238],
   [62]]

def chargeB : Table :=
  [[0,-1771135,-54813388,15064450,-3652963,932269,-112391],
   [40566782,16284233,61925584,-49471557,14279998,-1493211],
   [-36494593,5586917,13616820,-5110899,480539],
   [-5803669,-2057146,859316,196919],
   [735186,-710545,-67448],
   [185087,1764],
   [-413]]

def trial_boundary_stmt : Prop :=
  ∀ c : ℝ, atPoint c 0 trial = 0

theorem trial_boundary : trial_boundary_stmt := by
  intro c
  simp [atPoint, rowAt, trial]

def line_policies_stmt : Prop :=
  ∀ c d : ℝ,
    let x := c-d
    atPoint c d coord = x ∧
    atPoint c d current =
      -85010316-62192901*x-15733830*x^2-1075489*x^3+299352*x^4+47011*x^5 ∧
    atPoint c d (dc current) =
      -62192901-2*15733830*x-3*1075489*x^2+4*299352*x^3+5*47011*x^4 ∧
    atPoint c d slow =
      34501654*x+4872853*x^2-741574*x^3-58117*x^4+22519*x^5 ∧
    atPoint c d fast =
      347490789*x+176918247*x^2+22454436*x^3-4329627*x^4-904122*x^5

set_option maxHeartbeats 1800000 in
theorem line_policies : line_policies_stmt := by
  intro c d
  have der : dc current =
      [[-62192901,31467660,-3226467,-1197408,235055],
       [-31467660,6452934,3592224,-940220],[-3226467,-3592224,1410330],
       [1197408,-940220],[235055]] := by decide +kernel
  simp only [der]
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    norm_num [coord, current, slow, fast, atPoint, rowAt] <;> ring

def cVar : Table := [[],[1]]
def dVar : Table := [[0,1]]
def combine (a b : Table) : Table :=
  sumTable (mulTable (dc a) (dc b)) (mulTable (dd a) (dd b))

-- Twice the weighted positive generator applied to the integer input.
def generator (u : Table) : Table :=
  let drift := sumTable (mulTable cVar (dc u)) (mulTable dVar (dd u))
  let lap := sumTable (dc (dc u)) (dd (dd u))
  sumTable (mulTable trial (sumTable (scale 2 drift) (scale (-1) lap)))
    (scale (-2) (combine trial u))

-- The residuals v_1,v_2 are in units of 1/(8 H) and 1/(56 H).
def resA : Table :=
  sumTable (scale (24*denominator) coord)
    (sumTable (scale (-16) current) (sumTable (scale (-36) slow) (scale (-1) fast)))

def resB : Table :=
  sumTable (scale (840*denominator) coord)
    (sumTable (scale (-112) current) (sumTable (scale (-7) slow) (scale (-228) fast)))

def normTable := square trial
def costTable := gradSquare trial

-- k = 702464 / (16 a q^2), j = 702464 / q.
def branch (a q k j : ℤ) (f p u v : Table) : Table :=
  let plusV := sumTable v (scale (8*q) f)
  let pos := sumTable (scale j (mulTable plusV p))
    (scale (-rateScale) (sumTable (scale (4*a) (square p)) (scale 2 (gradSquare p))))
  let neg := sumTable (scale (-k) (square v))
    (sumTable (scale (k*q) (combine v u)) (scale (-(k*q*q*(a/2))) (gradSquare u)))
  sumTable (mulTable normTable (sumTable pos neg))
    (scale (-(k*(q/2)*(q/2))) (square (generator u)))

def baseScore : Table :=
  let sumF := sumTable slow fast
  let diff := sumTable current (scale (-1) sumF)
  let lin := sumTable (mulTable coord diff) (scale (-1) (dc current))
  scale rateScale (mulTable normTable
    (sumTable (scale denominator lin) (scale (-1) (square current))))

def slowScore := branch 2 8 343 87808 slow testA chargeA resA
def fastScore := branch 14 56 1 12544 fast testB chargeB resB
def scoreTable := sumTable baseScore (sumTable slowScore fastScore)

def evaluate (c d : ℝ) (p : Table) := atPoint c d p / 100000000
def grad (c d : ℝ) (p u : Table) :=
  (evaluate c d (dc p)*evaluate c d (dc u) +
   evaluate c d (dd p)*evaluate c d (dd u))/2

lemma product_eval (c d : ℝ) (X Y : Table) :
    atPoint c d (mulTable X Y) = atPoint c d X * atPoint c d Y :=
  convolution c d X Y

lemma square_eval (c d : ℝ) (X : Table) :
    atPoint c d (square X) = (atPoint c d X)^2 := by
  rw [square, product_eval, pow_two]

def generator_eval_stmt : Prop :=
  ∀ (c d : ℝ) (u : Table),
    atPoint c d (generator u) / (2 * 100000000^2) =
    evaluate c d trial * (c * evaluate c d (dc u) + d * evaluate c d (dd u)
      - (evaluate c d (dc (dc u)) + evaluate c d (dd (dd u)))/2)
      - 2 * grad c d trial u

theorem generator_eval : generator_eval_stmt := by
  intro c d u
  have hc : atPoint c d cVar = c := by simp [cVar, rowAt, atPoint]
  have hd : atPoint c d dVar = d := by simp [dVar, rowAt, atPoint]
  simp only [generator, combine, grad, evaluate, table_sum, table_scale, product_eval, hc, hd]
  push_cast
  ring

def residuals_stmt : Prop :=
  ∀ c d : ℝ,
    let h := evaluate c d current
    let s := evaluate c d slow
    let t := evaluate c d fast
    evaluate c d resA / 8 = 3*(c-d)-2*h-2*(s/4+t/16)-4*s ∧
    evaluate c d resB / 56 = 15*(c-d)-2*h-2*(s/16+t/28)-4*t

theorem residuals : residuals_stmt := by
  intro c d
  simp only [resA, resB, evaluate, denominator, table_sum, table_scale, (line_policies c d).1]
  push_cast
  exact ⟨by ring, by ring⟩

def value (c d : ℝ) (P : Table) := atPoint c d P / (702464 * 100000000^4)

def oneBranch (c d a v : ℝ) (f p u vNum : Table) (q : ℝ) :=
  (evaluate c d trial)^2 *
    ((v + 8*evaluate c d f) * evaluate c d p
      - 4*(a*(evaluate c d p)^2 + grad c d p p)
      + (-(v^2) + 2*grad c d vNum u / q - a*grad c d u u)/(16*a))
    - (atPoint c d (generator u)/(2*100000000^2))^2/(16*a)

def slow_branch_stmt : Prop := ∀ c d : ℝ, value c d slowScore =
  oneBranch c d 2 (evaluate c d resA/8) slow testA chargeA resA 8

set_option maxHeartbeats 1400000 in
theorem slow_branch : slow_branch_stmt := by
  intro c d
  simp only [slowScore, branch, oneBranch, value, normTable, gradSquare, combine,
    table_sum, table_scale, square_eval, product_eval, rateScale, grad, evaluate]
  norm_num
  ring

def fast_branch_stmt : Prop := ∀ c d : ℝ, value c d fastScore =
  oneBranch c d 14 (evaluate c d resB/56) fast testB chargeB resB 56

set_option maxHeartbeats 1400000 in
theorem fast_branch : fast_branch_stmt := by
  intro c d
  simp only [fastScore, branch, oneBranch, value, normTable, gradSquare, combine,
    table_sum, table_scale, square_eval, product_eval, rateScale, grad, evaluate]
  norm_num
  ring

def integrand_stmt : Prop :=
  ∀ c d : ℝ, value c d scoreTable =
    (evaluate c d trial)^2 *
      ((c-d)*(evaluate c d current - evaluate c d slow - evaluate c d fast)
        - evaluate c d (dc current) - (evaluate c d current)^2)
    + oneBranch c d 2 (evaluate c d resA/8) slow testA chargeA resA 8
    + oneBranch c d 14 (evaluate c d resB/56) fast testB chargeB resB 56

theorem integrand : integrand_stmt := by
  intro c d
  rw [← slow_branch c d, ← fast_branch c d]
  simp only [scoreTable, baseScore, value, normTable, table_sum, table_scale,
    product_eval, square_eval, rateScale, denominator, evaluate, (line_policies c d).1]
  push_cast
  ring

-- 2^12 times each monomial moment, split according to the factor 1 / sqrt(pi).
def odds : ℕ → ℕ
  | 0 => 1
  | n+1 => (2*n+1)*odds n

def slot (odd : Bool) (i j : ℕ) : ℤ :=
  if i%2 == 1 then 0
  else if odd then
    if j%2 == 1 then ↑(odds (i/2) * (j/2).factorial * 2^(12-i/2)) else 0
  else
    if j%2 == 0 then ↑(odds (i/2) * odds (j/2) * 2^(12-i/2-j/2)) else 0

def rowValue (odd : Bool) (i : ℕ) : ℕ → Row → ℤ
  | _, [] => 0
  | j, x :: xs => x * slot odd i j + rowValue odd i (j+1) xs

def total (odd : Bool) : ℕ → Table → ℤ
  | _, [] => 0
  | i, x :: xs => rowValue odd i 0 x + total odd (i+1) xs

def degreesOK (X : Table) : Bool :=
  X.zipIdx.all fun row => row.1.zipIdx.all fun e =>
    e.1 == 0 || decide (row.2 + e.2 ≤ 22)

def gaussian (t : ℝ) (X : Table) : ℝ :=
  ((total false 0 X : ℝ) + (total true 0 X : ℝ) * t) / 4096

def degrees_stmt : Prop :=
  degreesOK normTable = true ∧ degreesOK costTable = true ∧ degreesOK scoreTable = true

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma degrees : degrees_stmt := by
  unfold degrees_stmt
  decide +kernel

def norm_coeffs_stmt : Prop :=
  total false 0 normTable = 22501614900730457600 ∧
  total true 0 normTable = -1045817087154585600

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma norm_coeffs : norm_coeffs_stmt := by
  unfold norm_coeffs_stmt
  decide +kernel

def cost_coeffs_stmt : Prop :=
  total false 0 costTable = 45569175672399795200 ∧
  total true 0 costTable = -2591497654709452800

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma cost_coeffs : cost_coeffs_stmt := by
  unfold cost_coeffs_stmt
  decide +kernel

def score_coeffs_stmt : Prop :=
  total false 0 scoreTable = -40922040379193664381294135484132534524006400 ∧
  total true 0 scoreTable = 72648669344319017733298349797078609469440000

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
lemma score_coeffs : score_coeffs_stmt := by
  unfold score_coeffs_stmt
  decide +kernel

def Z (t : ℝ) := gaussian t normTable / 100000000^2
def E (t : ℝ) := gaussian t costTable / (2 * 100000000^2)
def B (t : ℝ) := gaussian t scoreTable / (702464 * 100000000^4)

def integral_values_stmt : Prop :=
  ∀ t : ℝ, degreesOK scoreTable = true ∧
    Z t = (1757938664119567 - 81704459933952*t) / 3200000000000000 ∧
    E t = (1780045924703117 - 101230377137088*t) / 3200000000000000 ∧
    B t = (-399629300578063128723575541837231782461 +
      400*1773649153914038518879354243092739489*t) / (2809856*10^30)

theorem integral_values : integral_values_stmt := by
  intro t
  refine ⟨degrees.2.2, ?_⟩
  simp only [Z, E, B, gaussian, norm_coeffs.1, norm_coeffs.2, cost_coeffs.1,
    cost_coeffs.2, score_coeffs.1, score_coeffs.2]
  push_cast
  exact ⟨by ring, by ring, by ring⟩

def lo : ℝ := 56418958354775 / 100000000000000
def hi : ℝ := 56418958354776 / 100000000000000
def rootPi : ℝ := Real.sqrt Real.pi
def weight : ℝ := 1 / rootPi

def pi_interval_stmt : Prop := lo < weight ∧ weight < hi

theorem pi_interval : pi_interval_stmt := by
  have hp : 0 < rootPi := Real.sqrt_pos.2 Real.pi_pos
  have hr : rootPi^2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have ht : 0 < hi := by norm_num [hi]
  have ll : (lo * rootPi)^2 < 1 := by
    rw [mul_pow, hr]
    unfold lo
    linarith only [Real.pi_lt_d20]
  have uu : 1 < (hi * rootPi)^2 := by
    rw [mul_pow, hr]
    unfold hi
    linarith only [Real.pi_gt_d20]
  unfold pi_interval_stmt weight
  constructor
  · rw [lt_div_iff₀ hp]
    nlinarith only [ll]
  · rw [div_lt_iff₀ hp]
    nlinarith only [uu, mul_pos ht hp]

def threshold : ℝ := 23211 / 40000
def fine : ℝ := 580275433 / 1000000000

def certificate_stmt : Prop :=
  ∀ t : ℝ, lo ≤ t → t ≤ hi →
    1/2 < Z t ∧ 42/100 * Z t < B t ∧ B t < 43/100 * Z t ∧
    1/1000000 < (5-7*threshold)*Z t - E t + (2*threshold-1)*B t ∧
    0 < (5-7*fine)*Z t - E t + (2*fine-1)*B t

theorem certificate : certificate_stmt := by
  intro t hl hu
  obtain ⟨_, h₁, h₂, h₃⟩ := integral_values t
  rw [h₁, h₂, h₃]
  unfold threshold fine
  unfold lo at hl
  unfold hi at hu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [hl, hu]

def candidate_cost : ℝ := E weight / Z weight
def candidate_gain : ℝ := B weight / Z weight

def gain_range_stmt : Prop := 42/100 < candidate_gain ∧ candidate_gain < 43/100

theorem gain_range : gain_range_stmt := by
  obtain ⟨hz, hl, hu, _⟩ := certificate weight pi_interval.1.le pi_interval.2.le
  have hp : 0 < Z weight := by linarith
  exact ⟨(lt_div_iff₀ hp).mpr hl, (div_lt_iff₀ hp).mpr hu⟩

def margin_stmt : Prop :=
  0 < 5-7*fine - candidate_cost + (2*fine-1)*candidate_gain

theorem margin : margin_stmt := by
  obtain ⟨hz, _, _, _, h⟩ := certificate weight pi_interval.1.le pi_interval.2.le
  have hp : 0 < Z weight := by linarith
  unfold margin_stmt candidate_cost candidate_gain
  field_simp
  linarith only [h]

def numeric_bound_stmt : Prop :=
  ∀ γ : ℝ, 5 - 7*γ ≤ candidate_cost - (2*γ-1)*candidate_gain →
    23211/40000 < fine ∧ fine < γ

theorem numeric_bound : numeric_bound_stmt := by
  intro γ h
  refine ⟨by norm_num [fine], ?_⟩
  by_contra! hle
  have m : 0 ≤ (fine-γ)*(7-2*candidate_gain) := by
    apply mul_nonneg (sub_nonneg.mpr hle)
    linarith only [gain_range.2]
  have hpos := margin
  unfold margin_stmt at hpos
  linarith only [m, hpos, h]

section InverseBounds

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def sym (A : V →ₗ[ℝ] V) : Prop :=
  ∀ x y : V, ⟪x, A y⟫ = ⟪y, A x⟫

def psd (A : V →ₗ[ℝ] V) : Prop := ∀ x : V, 0 ≤ ⟪x, A x⟫

def solves (a : ℝ) (A R : V →ₗ[ℝ] V) : Prop :=
  ∀ x, a • R x + A (R x) = x

def step_positive_stmt : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Q : H →ₗ[ℝ] H) (a : ℝ), 0 ≤ a → sym Q →
    (∀ v, ⟪Q v, Q v⟫ ≤ ⟪v, v⟫) →
    sym (a • (LinearMap.id - Q)) ∧ psd (a • (LinearMap.id - Q))

theorem step_positive : step_positive_stmt := by
  intro H _ _ Q a ha hq hn
  constructor
  · intro v w
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      real_inner_smul_right, inner_sub_right]
    rw [hq v w, real_inner_comm v w]
  · intro v
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      real_inner_smul_right, inner_sub_right]
    apply mul_nonneg ha
    have h : 0 ≤ ⟪v - Q v, v - Q v⟫ := real_inner_self_nonneg
    simp only [inner_sub_left, inner_sub_right] at h
    rw [real_inner_comm v (Q v)] at h
    linarith only [h, hn v]

def symmetric_inverse_stmt : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A R : H →ₗ[ℝ] H) (a : ℝ), sym A → solves a A R → sym R

theorem symmetric_inverse : symmetric_inverse_stmt := by
  intro H _ _ A R a hs hv x y
  calc
    ⟪x, R y⟫ = ⟪a • R x + A (R x), R y⟫ := by rw [hv x]
    _ = ⟪a • R y + A (R y), R x⟫ := by
      simp only [inner_add_left, real_inner_smul_left]
      rw [real_inner_comm (R y) (R x), real_inner_comm (R y) (A (R x)),
        real_inner_comm (R x) (A (R y)), hs (R x) (R y)]
    _ = ⟪y, R x⟫ := by rw [hv y]

lemma lower_diff (A : V →ₗ[ℝ] V) (a t : ℝ) (hs : sym A) (p y : V) :
    let z := a • y + A y
    ⟪z, y⟫ - (2*t*⟪z, p⟫ - t^2*(a*⟪p, p⟫ + ⟪p, A p⟫)) =
      a*⟪y - t • p, y - t • p⟫ + ⟪y - t • p, A (y - t • p)⟫ := by
  dsimp only
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_add_left,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm y p, real_inner_comm y (A y), real_inner_comm p (A y), hs y p]
  ring

lemma upper_diff (A : V →ₗ[ℝ] V) (a : ℝ) (hs : sym A) (u y : V) :
    let v := a • y + A y
    ⟪v, v⟫ - 2*⟪v, A u⟫ + a*⟪u, A u⟫ + ⟪A u, A u⟫ - a*⟪v, y⟫ =
      a*⟪y-u, A (y-u)⟫ + ⟪A (y-u), A (y-u)⟫ := by
  dsimp only
  simp only [map_sub, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm y (A y), real_inner_comm (A y) (A u), hs y u]
  ring

def lower_test_stmt : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A R : H →ₗ[ℝ] H) (a t : ℝ), 0 ≤ a → sym A → psd A → solves a A R →
    ∀ z p, 2*t*⟪z, p⟫ - t^2*(a*⟪p, p⟫+⟪p, A p⟫) ≤ ⟪z, R z⟫

theorem lower_test : lower_test_stmt := by
  intro H _ _ A R a t ha hs hp hv z p
  have h := lower_diff A a t hs p (R z)
  dsimp only at h
  rw [hv z] at h
  rw [← sub_nonneg, h]
  exact add_nonneg (mul_nonneg ha real_inner_self_nonneg) (hp _)

def upper_test_stmt : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A R : H →ₗ[ℝ] H) (a : ℝ), 0 ≤ a → sym A → psd A → solves a A R →
    ∀ v u, a*⟪v, R v⟫ ≤ ⟪v, v⟫ - 2*⟪v, A u⟫ + a*⟪u, A u⟫ + ⟪A u, A u⟫

theorem upper_test : upper_test_stmt := by
  intro H _ _ A R a ha hs hp hv v u
  have h := upper_diff A a hs u (R v)
  dsimp only at h
  rw [hv v] at h
  rw [← sub_nonneg, h]
  exact add_nonneg (mul_nonneg ha (hp _)) real_inner_self_nonneg

def polarized_stmt : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R : H →ₗ[ℝ] H), sym R → ∀ (D : ℝ) (f w : H),
    ⟪w + D • f, R (w + D • f)⟫ - ⟪w - D • f, R (w - D • f)⟫ =
      4*D*⟪f, R w⟫

theorem polarized : polarized_stmt := by
  intro H _ _ R hr D f w
  simp only [map_sub, map_add, map_smul, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [hr w f]
  ring

def two_tests_stmt : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A R : H →ₗ[ℝ] H) (a D : ℝ), 0 < a → 0 < D → sym A → psd A → solves a A R →
    ∀ f w p u : H,
      let v := w - D • f
      ⟪w + D • f, p⟫ - D*(a*⟪p, p⟫+⟪p, A p⟫)
        + (-⟪v, v⟫+2*⟪v, A u⟫-a*⟪u, A u⟫-⟪A u, A u⟫)/(4*a*D) ≤ ⟪f, R w⟫

theorem two_tests : two_tests_stmt := by
  intro H _ _ A R a D ha hd hs hp hv f w p u
  have pos := lower_test H A R a (2*D) ha.le hs hp hv (w + D • f) p
  have neg := upper_test H A R a ha.le hs hp hv (w - D • f) u
  have diff := polarized H R (symmetric_inverse H A R a hs hv) D f w
  dsimp only
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < 4*a*D)]
  linarith only [mul_le_mul_of_nonneg_left pos ha.le, neg, congrArg (fun b : ℝ => a*b) diff]

end InverseBounds

section Stationary

-- H contains functions of the current state. W contains functions of the path.
structure ShiftLaw (H W : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] where
  read : H →ₗ[ℝ] W
  tick : W →ₗ[ℝ] W
  Q : H →ₗ[ℝ] H
  read_pair : ∀ x y, ⟪read x, read y⟫ = ⟪x, y⟫
  stationary : ∀ u v, ⟪tick u, tick v⟫ = ⟪u, v⟫
  transition : ∀ x y, ⟪read x, tick (read y)⟫ = ⟪x, Q y⟫

variable {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def memory (P : ShiftLaw H W) (s r : ℝ) (f : H) (m : W) : Prop :=
  P.tick m = r • m + s • P.read f ∧ ∀ b, ⟪m, P.tick (P.read b)⟫ = ⟪m, P.read (P.Q b)⟫

def resolvent (Q R : H →ₗ[ℝ] H) (s r : ℝ) : Prop :=
  ∀ b, R b - r • Q (R b) = s • b

def resolvent_solves_stmt : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Q R : V →ₗ[ℝ] V) (s r : ℝ), 0 < s → resolvent Q R s r →
    solves ((1-r)/s) ((r/s) • (LinearMap.id-Q)) R

theorem resolvent_solves : resolvent_solves_stmt := by
  intro V _ _ Q R s r hs h b
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]
  calc
    _ = s⁻¹ • (R b - r • Q (R b)) := by
      rw [smul_sub, smul_sub, ← smul_assoc, smul_eq_mul, ← add_sub_assoc,
        ← add_smul, ← add_div, sub_add_cancel, one_div, div_eq_inv_mul]
    _ = b := by rw [h, inv_smul_smul₀ hs.ne']

def recursion_stmt : Prop :=
  ∀ (V U : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (P : ShiftLaw V U)
    (s r : ℝ) (f b : V) (m : U), memory P s r f m →
    ⟪m, P.read b⟫ = r*⟪m, P.read (P.Q b)⟫ + s*⟪f, P.Q b⟫

theorem recursion : recursion_stmt := by
  intro V U _ _ _ _ P s r f b m hm
  calc
    _ = ⟪P.tick m, P.tick (P.read b)⟫ := (P.stationary _ _).symm
    _ = _ := by rw [hm.1, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hm.2, P.transition]

def current_pair_stmt : Prop :=
  ∀ (V U : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (P : ShiftLaw V U)
    (s r : ℝ) (f b : V) (m : U) (R : V →ₗ[ℝ] V),
    0 < s → memory P s r f m → resolvent P.Q R s r →
    ⟪m, P.read b⟫ = ⟪f, P.Q (R b)⟫

theorem current_pair : current_pair_stmt := by
  intro V U _ _ _ _ P s r f b m R hs hm hr
  have e := recursion V U P s r f (R b) m hm
  have d := congrArg (fun x : V => ⟪m, P.read x⟫) (hr b)
  simp only [map_sub, map_smul, inner_sub_right, real_inner_smul_right] at d
  apply mul_left_cancel₀ hs.ne'
  linarith only [d, e]

def mixed_pair_stmt : Prop :=
  ∀ (V U : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (P : ShiftLaw V U)
    (s r t : ℝ) (f g : V) (m n : U) (R T : V →ₗ[ℝ] V),
    0 < s → memory P s r f m → memory P s t g n →
    resolvent P.Q R s r → resolvent P.Q T s t →
    (1-r*t)*⟪m,n⟫ = s*(⟪f,R g⟫ + ⟪g,T f⟫ - s*⟪f,g⟫)

theorem mixed_pair : mixed_pair_stmt := by
  intro V U _ _ _ _ P s r t f g m n R T hs hm hn hr ht
  have e := P.stationary m n
  rw [hm.1, hn.1] at e
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, P.read_pair] at e
  rw [real_inner_comm n (P.read f), current_pair V U P s r f g m R hs hm hr,
    current_pair V U P s t g f n T hs hn ht] at e
  have d := congrArg (fun x : V => ⟪f, x⟫) (hr g)
  have c := congrArg (fun x : V => ⟪g, x⟫) (ht f)
  simp only [inner_sub_right, real_inner_smul_right] at d c
  rw [real_inner_comm f g] at c
  linear_combination -e - s*d - s*c

def innovation_stmt : Prop :=
  ∀ (V U : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (P : ShiftLaw V U)
    (s r ρ : ℝ) (f x : V) (m : U) (R : V →ₗ[ℝ] V),
    0 < s → 0 < r → memory P s r f m → resolvent P.Q R s r →
    ⟪m, P.tick (P.read x) - ρ • P.read x⟫ / s =
      ((r⁻¹ - ρ) / s)*⟪f, P.Q (R x)⟫ - r⁻¹*⟪f, P.Q x⟫

theorem innovation : innovation_stmt := by
  intro V U _ _ _ _ P s r ρ f x m R hs hr hm hv
  rw [inner_sub_right, real_inner_smul_right, hm.2,
    ← current_pair V U P s r f x m R hs hm hv]
  have e := recursion V U P s r f x m hm
  field_simp
  linarith only [e]

end Stationary

section Score

variable {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {J : ℕ}

def pathGain (s ρ κ : ℝ) (P : ShiftLaw H W) (x h : H) (m : Fin J → W) : ℝ :=
  let y := P.read h + ∑ j, m j
  ⟪y, P.tick (P.read x) - ρ • P.read x⟫/s - κ*⟪y,y⟫

def direct (s ρ κ : ℝ) (Q : H →ₗ[ℝ] H) (x h : H) :=
  ⟪h, Q x - ρ • x⟫/s - κ*⟪h,h⟫

def score_expansion_stmt : Prop :=
  ∀ (V U : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (J : ℕ)
    (s ρ κ : ℝ) (P : ShiftLaw V U) (x h : V) (m : Fin J → U),
    pathGain s ρ κ P x h m = direct s ρ κ P.Q x h +
      ∑ j, (⟪m j, P.tick (P.read x) - ρ • P.read x⟫/s -
        2*κ*⟪m j, P.read h⟫ - κ*∑ k, ⟪m j, m k⟫)

theorem score_expansion : score_expansion_stmt := by
  intro V U _ _ _ _ J s ρ κ P x h m
  unfold pathGain direct
  dsimp only
  rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm (∑ i, m i) (P.read h), P.read_pair]
  rw [inner_sub_right, real_inner_smul_right, P.transition, P.read_pair,
    inner_sub_right h, real_inner_smul_right]
  simp only [sum_inner, inner_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div]
  have swap : (∑ i, ∑ j, ⟪m j, m i⟫) = ∑ i, ∑ j, ⟪m i, m j⟫ :=
    Finset.sum_comm
  rw [swap]
  ring

def tilt (s ρ r : ℝ) := (r⁻¹ - ρ)/s
def common (s r t : ℝ) := s/(1-r*t)

def shifted (s ρ κ : ℝ) (r : Fin J → ℝ) (f : Fin J → H) (x h : H) (j : Fin J) :=
  ((r j)⁻¹*tilt s ρ (r j)) • x - (2*κ*(r j)⁻¹) • h -
    ∑ k, (2*κ*common s (r j) (r k)) • f k

def remainder (s ρ κ : ℝ) (r : Fin J → ℝ) (Q : H →ₗ[ℝ] H)
    (f : Fin J → H) (x h : H) (j : Fin J) :=
  -(r j)⁻¹*⟪f j,Q x⟫ - s*(r j)⁻¹*tilt s ρ (r j)*⟪f j,x⟫ +
    2*s*κ*(r j)⁻¹*⟪f j,h⟫ + ∑ k, s*κ*common s (r j) (r k)*⟪f j,f k⟫

def unshifted (s ρ κ : ℝ) (r : Fin J → ℝ) (Q : H →ₗ[ℝ] H)
    (f : Fin J → H) (x h : H) : ℝ :=
  direct s ρ κ Q x h + ∑ j, remainder s ρ κ r Q f x h j

def remove_q_stmt : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s r : ℝ) (f b : V) (Q R : V →ₗ[ℝ] V),
    0 < r → resolvent Q R s r →
    ⟪f,Q (R b)⟫ = r⁻¹ * (⟪f,R b⟫ - s*⟪f,b⟫)

theorem remove_q : remove_q_stmt := by
  intro V _ _ s r f b Q R hr hv
  have e := congrArg (fun x : V => ⟪f,x⟫) (hv b)
  simp only [inner_sub_right, real_inner_smul_right] at e
  rw [inv_mul_eq_div, eq_div_iff hr.ne']
  linarith only [e]

def ordered_pairs_stmt : Prop :=
  ∀ (J : ℕ) (s : ℝ) (r : Fin J → ℝ) (L D C : Fin J → Fin J → ℝ),
    (∀ j k, 0 < 1-r j*r k) →
    (∀ j k, (1-r j*r k)*C j k = s*(L j k+L k j-s*D j k)) →
    ∑ j, ∑ k, C j k = ∑ j, ∑ k, common s (r j) (r k)*(2*L j k-s*D j k)

theorem ordered_pairs : ordered_pairs_stmt := by
  intro J s r L D C hr hc
  have e : ∀ j k, C j k = common s (r j) (r k)*(2*L j k-s*D j k)
        + (common s (r k) (r j)*L k j - common s (r j) (r k)*L j k) := by
    intro j k
    unfold common
    rw [mul_comm (r k) (r j)]
    have hp := hr j k
    field_simp
    linarith only [hc j k]
  have swap := Finset.sum_comm (s := (Finset.univ : Finset (Fin J)))
    (t := (Finset.univ : Finset (Fin J)))
    (f := fun j k => common s (r k) (r j)*L k j)
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [swap, sub_self, add_zero]

def gain_exact_stmt : Prop :=
  ∀ (V U : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (J : ℕ)
    (s ρ κ : ℝ) (P : ShiftLaw V U) (x h : V) (r : Fin J → ℝ)
    (f : Fin J → V) (m : Fin J → U) (R : Fin J → V →ₗ[ℝ] V),
    0 < s → (∀ j, 0 < r j) → (∀ j k, 0 < 1-r j*r k) →
    (∀ j, memory P s (r j) (f j) (m j)) →
    (∀ j, resolvent P.Q (R j) s (r j)) →
    pathGain s ρ κ P x h m = unshifted s ρ κ r P.Q f x h +
      ∑ j, ⟪f j, R j (shifted s ρ κ r f x h j)⟫

theorem gain_exact : gain_exact_stmt := by
  intro V U _ _ _ _ J s ρ κ P x h r f m R hs hr hpair hm hv
  have paired := ordered_pairs J s r (fun j k => ⟪f j, R j (f k)⟫)
    (fun j k => ⟪f j, f k⟫) (fun j k => ⟪m j, m k⟫) hpair
    (fun j k => mixed_pair V U P s (r j) (r k) (f j) (f k) (m j) (m k) (R j)
      (R k) hs (hm j) (hm k) (hv j) (hv k))
  rw [score_expansion V U J s ρ κ P x h m, unshifted, add_assoc]
  apply congrArg (fun y => direct s ρ κ P.Q x h + y)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, paired, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [innovation V U P s (r j) ρ (f j) x (m j) (R j) hs (hr j) (hm j) (hv j),
    current_pair V U P s (r j) (f j) h (m j) (R j) hs (hm j) (hv j),
    remove_q V s (r j) (f j) x P.Q (R j) (hr j) (hv j),
    remove_q V s (r j) (f j) h P.Q (R j) (hr j) (hv j)]
  simp only [remainder, shifted, tilt, map_sub, map_smul, map_sum,
    inner_sub_right, real_inner_smul_right, inner_sum]
  have distribute :
      κ*(∑ k, common s (r j) (r k)*(2*⟪f j,R j (f k)⟫-s*⟪f j,f k⟫)) =
        (∑ k, 2*κ*common s (r j) (r k)*⟪f j,R j (f k)⟫) -
        ∑ k, s*κ*common s (r j) (r k)*⟪f j,f k⟫ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [distribute]
  ring

end Score

section FiniteTest

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def charge (D a : ℝ) (A : H →ₗ[ℝ] H) (f w p u : H) : ℝ :=
  let v := w - D • f
  ⟪w + D • f,p⟫ - D*(a*⟪p,p⟫ + ⟪p,A p⟫) +
    (-⟪v,v⟫ + 2*⟪v,A u⟫ - a*⟪u,A u⟫ - ⟪A u,A u⟫)/(4*a*D)

def estimate {J : ℕ} (s ρ κ D : ℝ) (r : Fin J → ℝ) (Q : H →ₗ[ℝ] H)
    (f p u : Fin J → H) (x h : H) :=
  unshifted s ρ κ r Q f x h +
    ∑ j, charge D ((1-r j)/s) ((r j/s) • (LinearMap.id-Q)) (f j)
      (shifted s ρ κ r f x h j) (p j) (u j)

def finite_test_stmt : Prop :=
  ∀ (V U : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (J : ℕ)
    (s ρ κ D : ℝ) (P : ShiftLaw V U) (x h : V) (r : Fin J → ℝ)
    (f p u : Fin J → V) (m : Fin J → U) (R : Fin J → V →ₗ[ℝ] V),
    0 < s → 0 < D → (∀ j, 0 < r j) → (∀ j, r j < 1) →
    sym P.Q → (∀ v, ⟪P.Q v,P.Q v⟫ ≤ ⟪v,v⟫) →
    (∀ j, memory P s (r j) (f j) (m j)) →
    (∀ j, resolvent P.Q (R j) s (r j)) →
    estimate s ρ κ D r P.Q f p u x h ≤ pathGain s ρ κ P x h m

theorem finite_test : finite_test_stmt := by
  intro V U _ _ _ _ J s ρ κ D P x h r f p u m R hs hd hr hr' hq hn hm hv
  have hpair : ∀ i j, 0 < 1-r i*r j := by
    intro i j
    have ht := mul_lt_mul_of_pos_left (hr' j) (hr i)
    linarith only [ht, hr' i]
  rw [gain_exact V U J s ρ κ P x h r f m R hs hr hpair hm hv, estimate]
  apply add_le_add le_rfl
  refine Finset.sum_le_sum ?_
  intro j _
  have hpos := step_positive V P.Q (r j / s) (div_pos (hr j) hs).le hq hn
  have hlo := div_pos (sub_pos.mpr (hr' j)) hs
  exact two_tests V _ _ _ D hlo hd hpos.1 hpos.2
    (resolvent_solves V P.Q (R j) s (r j) hs (hv j)) (f j)
    (shifted s ρ κ r f x h j) (p j) (u j)

-- An alternating two-point stationary law on its mean-zero subspace.
def alternating : ShiftLaw ℝ ℝ where
  read := LinearMap.id
  tick := -LinearMap.id
  Q := -LinearMap.id
  read_pair := by intros; rfl
  stationary := by
    intro u v
    simp only [LinearMap.neg_apply, LinearMap.id_apply, inner_neg_left, inner_neg_right, neg_neg]
  transition := by intros; rfl

def alternating_laws_stmt : Prop :=
  sym alternating.Q ∧
    (∀ x, ⟪alternating.Q x,alternating.Q x⟫ ≤ ⟪x,x⟫) ∧
    ∀ (s r f : ℝ), 0 < r →
      memory alternating s r f (-(s/(1+r))*f) ∧
      resolvent alternating.Q ((s/(1+r)) • LinearMap.id) s r

theorem alternating_laws : alternating_laws_stmt := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp only [alternating, LinearMap.neg_apply, LinearMap.id_apply, inner_neg_right]
    rw [real_inner_comm x y]
  · intro x
    exact (alternating.stationary x x).le
  · intro s r f hr
    have hp : 0 < 1+r := by linarith
    refine ⟨⟨?_, fun _ => rfl⟩, ?_⟩
    · simp only [alternating, LinearMap.neg_apply, LinearMap.id_apply, smul_eq_mul]
      field_simp
      ring
    · intro b
      simp only [alternating, LinearMap.neg_apply, LinearMap.id_apply,
        LinearMap.smul_apply, smul_eq_mul]
      field_simp
      ring

def alternating_gain_stmt : Prop :=
  pathGain 1 0 1 alternating 1 0 (fun _ : Fin 1 => (-1/2 : ℝ)) = (1/4 : ℝ)

theorem alternating_gain : alternating_gain_stmt := by
  norm_num [alternating_gain_stmt, pathGain, alternating, RCLike.inner_apply]

end FiniteTest

section EntropyCost

-- Express both inequalities in the entropy cost estimate in unnormalised form.
def cost_bound_stmt : Prop :=
  ∀ (Zs Z0 C e s : ℝ), 0 < s → 0 < Zs →
    Zs*C ≤ Z0-Zs → Z0-Zs ≤ e → C/s ≤ e/(s*Zs)

theorem cost_bound : cost_bound_stmt := by
  intro zs z c e s hs hz h1 h2
  field_simp
  linarith only [h1,h2]

def cost_integrand_stmt : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b → a*b*Real.log (a/b) ≤ a^2-a*b

theorem cost_integrand : cost_integrand_stmt := by
  intro a b ha hb
  apply le_trans (mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos ha hb)) (mul_pos ha hb).le)
  field_simp
  exact le_of_eq (by ring)

end EntropyCost

section Differential

def indexRow (n : ℕ) (X : Row) : Row :=
  (X.zipIdx n).map (fun v => ((v.2+1 : ℕ) : ℤ) * v.1)

def indexTable (n : ℕ) (X : Table) : Table :=
  (X.zipIdx n).map (fun v => stretch ((v.2+1 : ℕ) : ℤ) v.1)

lemma index_row (d : ℝ) (X : Row) (n : ℕ) :
    rowAt d (indexRow n X) = ((n:ℝ)+1)*rowAt d X + d*rowAt d (diffRow X) := by
  induction X generalizing n with
  | nil => simp [indexRow, diffRow, rowAt]
  | cons a x ih =>
    have ht : indexRow n (a :: x) = ((n+1 : ℕ) : ℤ) * a :: indexRow (n+1) x := by
      simp [indexRow]
    rw [ht, show diffRow (a :: x) = indexRow 0 x from rfl, rowAt, rowAt, ih 0, ih (n+1)]
    push_cast
    ring

lemma index_table (c d : ℝ) (X : Table) (n : ℕ) :
    atPoint c d (indexTable n X) =
      ((n:ℝ)+1)*atPoint c d X + c*atPoint c d (dc X) := by
  induction X generalizing n with
  | nil => simp [indexTable, dc, atPoint]
  | cons a x ih =>
    have ht : indexTable n (a :: x) = stretch ((n+1 : ℕ) : ℤ) a :: indexTable (n+1) x := by
      simp [indexTable]
    rw [ht, show dc (a :: x) = indexTable 0 x from rfl, atPoint, atPoint,
      row_scale, ih 0, ih (n+1)]
    push_cast
    ring

lemma row_derivative (d : ℝ) (X : Row) :
    HasDerivAt (fun t => rowAt t X) (rowAt d (diffRow X)) d := by
  induction X with
  | nil => exact hasDerivAt_const d (0:ℝ)
  | cons a x ih =>
    rw [show diffRow (a :: x) = indexRow 0 x from rfl, index_row]
    simpa only [rowAt, Nat.cast_zero, zero_add, one_mul] using
      (((hasDerivAt_id' d).fun_mul ih).const_add (a:ℝ))

def c_derivative_stmt : Prop :=
  ∀ (X : Table) (c d : ℝ),
    HasDerivAt (fun t => atPoint t d X) (atPoint c d (dc X)) c

theorem c_derivative : c_derivative_stmt := by
  intro X c d
  induction X with
  | nil => exact hasDerivAt_const c (0:ℝ)
  | cons a x ih =>
    rw [show dc (a :: x) = indexTable 0 x from rfl, index_table]
    simpa only [atPoint, Nat.cast_zero, zero_add, one_mul] using
      (((hasDerivAt_id' c).fun_mul ih).const_add (rowAt d a))

def d_derivative_stmt : Prop :=
  ∀ (X : Table) (c d : ℝ),
    HasDerivAt (fun t => atPoint c t X) (atPoint c d (dd X)) d

theorem d_derivative : d_derivative_stmt := by
  intro X c d
  induction X with
  | nil => exact hasDerivAt_const d (0:ℝ)
  | cons a x ih =>
    rw [show dd (a :: x) = diffRow a :: dd x from rfl, atPoint]
    exact (row_derivative d a).add (ih.const_mul c)

def energy_table_stmt : Prop :=
  ∀ (c d : ℝ), atPoint c d normTable / 100000000^2 = (evaluate c d trial)^2 ∧
    atPoint c d costTable / (2*100000000^2) = grad c d trial trial

theorem energy_table : energy_table_stmt := by
  intro c d
  simp only [normTable, costTable, gradSquare, table_sum, square_eval, grad, evaluate]
  exact ⟨by ring, by ring⟩

def tilt_nonzero_stmt : Prop := 0 < evaluate 0 1 trial

theorem tilt_nonzero : tilt_nonzero_stmt := by
  norm_num [tilt_nonzero_stmt, evaluate, atPoint, rowAt, trial]

end Differential

/-! ## Strict record profiles

Use the two contributions as data. A weight gives the pair (w,1/w) and a
sign gives (1,0) or (0,1). The scan definitions test every subsequent rank.
The cheaper composition law only uses the two extrema of the later block.
-/

section RankBlocks

structure Turn where
  rank : ℕ
  pos : ℝ
  neg : ℝ
  hp : 0 ≤ pos
  hn : 0 ≤ neg

structure Profile where
  lo : ℕ
  hi : ℕ
  up : ℕ → ℝ
  down : ℕ → ℝ

def readUp : List Turn → ℕ → ℝ
  | [], _ => 0
  | v :: vs, k => (if v.rank < k ∧ ∀ z ∈ vs, v.rank < z.rank then v.pos else 0)
      + readUp vs k

def readDown : List Turn → ℕ → ℝ
  | [], _ => 0
  | v :: vs, k => (if k < v.rank ∧ ∀ z ∈ vs, z.rank < v.rank then v.neg else 0)
      + readDown vs k

def literal (xs : List Turn) (u : Profile) : Prop :=
  (∀ r, r < u.lo ↔ ∀ z ∈ xs, r < z.rank) ∧
  (∀ r, u.hi < r ↔ ∀ z ∈ xs, z.rank < r) ∧
  (∀ k, u.up k = readUp xs k) ∧ (∀ k, u.down k = readDown xs k)

def oneTurn (x : Turn) : Profile where
  lo := x.rank
  hi := x.rank
  up k := if x.rank < k then x.pos else 0
  down k := if k < x.rank then x.neg else 0

def connect (x y : Profile) : Profile where
  lo := min x.lo y.lo
  hi := max x.hi y.hi
  up k := x.up (min k y.lo) + y.up k
  down k := x.down (max k y.hi) + y.down k

def record_single_stmt : Prop := ∀ v, literal [v] (oneTurn v)

theorem record_single : record_single_stmt := by
  intro v
  simp [literal, oneTurn, readUp, readDown]

def record_up_stmt : Prop :=
  ∀ (xs ys : List Turn) (r k : ℕ),
    (∀ a, a < r ↔ ∀ z ∈ ys, a < z.rank) →
    readUp (xs ++ ys) k = readUp xs (min k r) + readUp ys k

theorem record_up : record_up_stmt := by
  intro xs ys r k hr
  induction xs with
  | nil => simp [readUp]
  | cons v vs ih =>
    have test : (v.rank < k ∧ ∀ z ∈ vs ++ ys, v.rank < z.rank) ↔
        (v.rank < min k r ∧ ∀ z ∈ vs, v.rank < z.rank) := by
      simp only [List.mem_append, lt_min_iff, hr]
      constructor
      · rintro ⟨h,g⟩
        exact ⟨⟨h, fun z hz => g z (Or.inr hz)⟩, fun z hz => g z (Or.inl hz)⟩
      · rintro ⟨⟨h,u⟩,v'⟩
        exact ⟨h, fun z hz => hz.elim (v' z) (u z)⟩
    simp only [List.cons_append, readUp, test, ih, add_assoc]

def record_down_stmt : Prop :=
  ∀ (xs ys : List Turn) (r k : ℕ),
    (∀ a, r < a ↔ ∀ z ∈ ys, z.rank < a) →
    readDown (xs ++ ys) k = readDown xs (max k r) + readDown ys k

theorem record_down : record_down_stmt := by
  intro xs ys r k hr
  induction xs with
  | nil => simp [readDown]
  | cons v vs ih =>
    have test : (k < v.rank ∧ ∀ z ∈ vs ++ ys, z.rank < v.rank) ↔
        (max k r < v.rank ∧ ∀ z ∈ vs, z.rank < v.rank) := by
      simp only [List.mem_append, max_lt_iff, hr]
      constructor
      · rintro ⟨h,g⟩
        exact ⟨⟨h, fun z hz => g z (Or.inr hz)⟩, fun z hz => g z (Or.inl hz)⟩
      · rintro ⟨⟨h,u⟩,v'⟩
        exact ⟨h, fun z hz => hz.elim (v' z) (u z)⟩
    simp only [List.cons_append, readDown, test, ih, add_assoc]

def record_join_stmt : Prop :=
  ∀ (xs ys : List Turn) (x y : Profile), literal xs x → literal ys y →
    literal (xs ++ ys) (connect x y)

theorem record_join : record_join_stmt := by
  intro xs ys x y hx hy
  obtain ⟨a,b,c,d⟩ := hx
  obtain ⟨e,f,g,h⟩ := hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    simp only [connect, lt_min_iff, a, e, List.mem_append]
    exact ⟨fun p z hz => hz.elim (p.1 z) (p.2 z),
      fun p => ⟨fun z hz => p z (Or.inl hz), fun z hz => p z (Or.inr hz)⟩⟩
  · intro r
    simp only [connect, max_lt_iff, b, f, List.mem_append]
    exact ⟨fun p z hz => hz.elim (p.1 z) (p.2 z),
      fun p => ⟨fun z hz => p z (Or.inl hz), fun z hz => p z (Or.inr hz)⟩⟩
  · intro k
    rw [record_up xs ys y.lo k e]
    exact congrArg₂ (· + ·) (c _) (g _)
  · intro k
    rw [record_down xs ys y.hi k f]
    exact congrArg₂ (· + ·) (d _) (h _)

def ties_replace_stmt : Prop :=
  ∀ (x y : Turn) (k : ℕ), x.rank = y.rank →
    readUp [x,y] k = readUp [y] k ∧ readDown [x,y] k = readDown [y] k

theorem ties_replace : ties_replace_stmt := by
  intro x y k h
  simp [readUp, readDown, h]

end RankBlocks

section ProfileAccuracy

def Lower (r x y : ℝ) : Prop := 0 ≤ y ∧ y ≤ x ∧ x ≤ r*y

def ProfileFit (r : ℝ) (u v : Profile) : Prop :=
  u.lo = v.lo ∧ u.hi = v.hi ∧
  (∀ k, Lower r (u.up k) (v.up k)) ∧ (∀ k, Lower r (u.down k) (v.down k))

def Rounded (q : ℝ → ℝ) (u : Profile) : Profile :=
  { u with up := fun k => q (u.up k), down := fun k => q (u.down k) }

def RoundLaw (b : ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → Lower b t (q t)

private lemma addLower {a c d e r : ℝ} (h : Lower r a c) (g : Lower r d e) :
    Lower r (a+d) (c+e) :=
  ⟨add_nonneg h.1 g.1, add_le_add h.2.1 g.2.1, by
    rw [mul_add]
    exact add_le_add h.2.2 g.2.2⟩

private lemma downLower {a c b r : ℝ} {q : ℝ → ℝ}
    (h : Lower r a c) (g : RoundLaw b q) (hr : 0 ≤ r) : Lower (r*b) a (q c) := by
  have w := g c h.1
  refine ⟨w.1, w.2.1.trans h.2.1, h.2.2.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left w.2.2 hr

def exact_merge_stmt : Prop :=
  ∀ (r : ℝ) (w x y z : Profile), ProfileFit r w x → ProfileFit r y z →
    ProfileFit r (connect w y) (connect x z)

theorem exact_merge : exact_merge_stmt := by
  intro r w x y z f g
  unfold ProfileFit
  simp only [connect, f.1, f.2.1, g.1, g.2.1, true_and]
  exact ⟨fun k => addLower (f.2.2.1 _) (g.2.2.1 k),
         fun k => addLower (f.2.2.2 _) (g.2.2.2 k)⟩

def rounded_merge_stmt : Prop :=
  ∀ (r b : ℝ) (q : ℝ → ℝ) (w x y z : Profile),
    0 ≤ r → RoundLaw b q → ProfileFit r w x → ProfileFit r y z →
    ProfileFit (r*b) (connect w y) (Rounded q (connect x z))

theorem rounded_merge : rounded_merge_stmt := by
  intro r b q w x y z hr hq f g
  have u := exact_merge r w x y z f g
  exact ⟨u.1, u.2.1, fun k => downLower (u.2.2.1 k) hq hr,
    fun k => downLower (u.2.2.2 k) hq hr⟩

inductive MergeTree where
  | tip (v : Turn)
  | join (s t : MergeTree)
  | score (s t : MergeTree)

def tall : MergeTree → ℕ
  | .tip _ => 0
  | .join s t => max (tall s) (tall t) + 1
  | .score s t => max (tall s) (tall t)

def playList : MergeTree → List Turn
  | .tip v => [v]
  | .join s t => playList s ++ playList t
  | .score s t => playList s ++ playList t

def exactProfile : MergeTree → Profile
  | .tip v => oneTurn v
  | .join s t => connect (exactProfile s) (exactProfile t)
  | .score s t => connect (exactProfile s) (exactProfile t)

def compressed (q : ℝ → ℝ) : MergeTree → Profile
  | .tip v => oneTurn v
  | .join s t => Rounded q (connect (compressed q s) (compressed q t))
  | .score s t => connect (compressed q s) (compressed q t)

def exact_flatten_stmt : Prop :=
  ∀ t : MergeTree, literal (playList t) (exactProfile t)

theorem exact_flatten : exact_flatten_stmt := by
  intro t
  induction t with
  | tip v => exact record_single v
  | join s t a c => exact record_join _ _ _ _ a c
  | score s t a c => exact record_join _ _ _ _ a c

private lemma lower_same {x r : ℝ} (hx : 0 ≤ x) (hr : 1 ≤ r) : Lower r x x := by
  exact ⟨hx, le_rfl, by simpa only [one_mul] using mul_le_mul_of_nonneg_right hr hx⟩

def tree_accuracy_stmt : Prop :=
  ∀ (b : ℝ) (q : ℝ → ℝ) (t : MergeTree) (d : ℕ), 1 ≤ b → RoundLaw b q →
    tall t ≤ d → ProfileFit (b^d) (exactProfile t) (compressed q t)

theorem tree_accuracy : tree_accuracy_stmt := by
  intro b q t d hb hq
  induction t generalizing d with
  | tip v =>
    intro _
    have h : 1 ≤ b^d := one_le_pow₀ hb
    refine ⟨rfl, rfl, fun _ => lower_same ?_ h, fun _ => lower_same ?_ h⟩
    · simp only [exactProfile, oneTurn]
      split
      · exact v.hp
      · exact le_rfl
    · simp only [exactProfile, oneTurn]
      split
      · exact v.hn
      · exact le_rfl
  | join s t a c =>
    cases d with
    | zero => simp [tall]
    | succ k =>
      intro hd
      have w := Nat.le_of_succ_le_succ hd
      rw [pow_succ]
      exact rounded_merge _ _ q _ _ _ _ (pow_nonneg (zero_le_one.trans hb) k) hq
        (a k ((le_max_left _ _).trans w)) (c k ((le_max_right _ _).trans w))
  | score s t a c =>
    intro hd
    have top : max (tall s) (tall t) ≤ d := hd
    exact exact_merge _ _ _ _ _ (a d ((le_max_left _ _).trans top))
      (c d ((le_max_right _ _).trans top))

def scan_accuracy_stmt : Prop :=
  ∀ (b : ℝ) (q : ℝ → ℝ) (t : MergeTree) (k : ℕ), 1 ≤ b → RoundLaw b q →
    Lower (b^tall t) (readUp (playList t) k) ((compressed q t).up k) ∧
    Lower (b^tall t) (readDown (playList t) k) ((compressed q t).down k)

theorem scan_accuracy : scan_accuracy_stmt := by
  intro b q t k hb hq
  have u := tree_accuracy b q t (tall t) hb hq le_rfl
  have a := exact_flatten t
  rw [← a.2.2.1 k, ← a.2.2.2 k]
  exact ⟨u.2.2.1 k, u.2.2.2 k⟩

end ProfileAccuracy

section FinitePrecision

def finite_grid_stmt : Prop :=
  ∀ (c b x : ℝ) (n : ℕ), 0 < c → 1 ≤ b → c ≤ x → x ≤ c*b^n →
    ∃ j ≤ n, Lower b x (c*b^j)

theorem finite_grid : finite_grid_stmt := by
  intro c b x n hc hb h
  have hb' := zero_le_one.trans hb
  induction n with
  | zero =>
    intro hx
    rw [pow_zero, mul_one] at hx
    refine ⟨0, le_rfl, ?_⟩
    rw [pow_zero, mul_one, hx.antisymm h]
    exact lower_same hc.le hb
  | succ n ih =>
    intro hx
    by_cases hy : x ≤ c*b^n
    · obtain ⟨j, hj, eq⟩ := ih hy
      exact ⟨j, hj.trans (Nat.le_succ _), eq⟩
    · refine ⟨n,Nat.le_succ n,mul_nonneg hc.le (pow_nonneg hb' n), (lt_of_not_ge hy).le, ?_⟩
      calc
        x ≤ c*b^(n+1) := hx
        _ = b*(c*b^n) := by ring

def geometric_bound_stmt : Prop :=
  ∀ (x : ℝ) (n : ℕ), 0 ≤ x → (1+x)^n * (1-(n:ℝ)*x) ≤ 1

theorem geometric_bound : geometric_bound_stmt := by
  intro x n hx
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (1+x)^(n+1) * (1-((n+1:ℕ):ℝ)*x) =
          (1+x)^n * (1-(n:ℝ)*x) - (1+x)^n * ((n:ℝ)+1) * x^2 := by
            push_cast
            ring
      _ ≤ (1+x)^n * (1-(n:ℝ)*x) := sub_le_self _ (by positivity)
      _ ≤ 1 := ih

def relative_error_stmt : Prop :=
  ∀ (δ : ℝ) (n : ℕ), 0 ≤ δ → δ ≤ 1 → 0 < n →
    (1+δ/(2*(n:ℝ)))^n ≤ 1+δ

theorem relative_error : relative_error_stmt := by
  intro δ n hδ u hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := geometric_bound (δ/(2*(n:ℝ))) n (by positivity)
  rw [show (n:ℝ)*(δ/(2*(n:ℝ))) = δ/2 by field_simp] at h
  apply le_of_mul_le_mul_right _ (show 0 < 1-δ/2 by linarith)
  exact h.trans (by nlinarith [mul_nonneg hδ (sub_nonneg.mpr u)])

def exponent_cost_stmt : Prop :=
  ∀ (m L a γ : ℝ), 0 < m → 2 ≤ L → (1:ℝ)/2 ≤ γ →
    (m+L-2)*γ ≤ 11+L+m*a → γ ≤ a+(12+L/2)/m

theorem exponent_cost : exponent_cost_stmt := by
  intro m L a γ hm hL hγ h
  rw [← sub_le_iff_le_add', le_div_iff₀ hm]
  nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hγ)]

end FinitePrecision

/-! Any finite nonempty maximum or minimum can be grouped into binary
choices. A stopping decision is an adversarial choice between the current
prefix and a continuation. Leaves use the scans, or the summaries computed
by the same prescribed tree with rounding only at its join vertices. -/

section FiniteGame

private lemma highLower {r u v x y : ℝ} (hr : 0 ≤ r) (a : Lower r u v) (c : Lower r x y) :
    Lower r (max u x) (max v y) := by
  refine ⟨a.1.trans (le_max_left _ _), max_le_max a.2.1 c.2.1, max_le ?_ ?_⟩
  · exact a.2.2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hr)
  · exact c.2.2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hr)

private lemma lowLower {r u v x y : ℝ} (a : Lower r u v) (c : Lower r x y) :
    Lower r (min u x) (min v y) := by
  refine ⟨le_min a.1 c.1, min_le_min a.2.1 c.2.1, ?_⟩
  rcases le_total v y with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans a.2.2
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans c.2.2

inductive GridGame where
  | stop (t : MergeTree)
  | pointer (l r : GridGame)
  | rule (l r : GridGame)

def budget : GridGame → ℕ
  | .stop t => tall t
  | .pointer l r => max (budget l) (budget r)
  | .rule l r => max (budget l) (budget r)

def minimax (pay : MergeTree → ℝ) : GridGame → ℝ
  | .stop t => pay t
  | .pointer l r => max (minimax pay l) (minimax pay r)
  | .rule l r => min (minimax pay l) (minimax pay r)

def recordPrice (useSigns : Bool) (a c : ℝ) : ℝ :=
  if useSigns then a+c else max a c

def directCost (n : ℕ) (useSigns : Bool) (t : MergeTree) : ℝ :=
  recordPrice useSigns (readUp (playList t) (n+1)) (readDown (playList t) 0)

def compactCost (q : ℝ → ℝ) (n : ℕ) (useSigns : Bool) (t : MergeTree) : ℝ :=
  recordPrice useSigns ((compressed q t).up (n+1)) ((compressed q t).down 0)

def minimax_accuracy_stmt : Prop :=
  ∀ (b : ℝ) (q : ℝ → ℝ) (n d : ℕ) (useSigns : Bool) (g : GridGame),
    1 ≤ b → RoundLaw b q → budget g ≤ d →
    Lower (b^d) (minimax (directCost n useSigns) g)
      (minimax (compactCost q n useSigns) g)

theorem minimax_accuracy : minimax_accuracy_stmt := by
  intro b q n d flag g hb hq
  have hr := pow_nonneg (zero_le_one.trans hb) d
  induction g with
  | stop t =>
    intro hd
    have w := tree_accuracy b q t d hb hq hd
    have a := exact_flatten t
    simp only [minimax, directCost, compactCost, ← a.2.2.1 (n+1), ← a.2.2.2 0]
    cases flag with
    | false => exact highLower hr (w.2.2.1 _) (w.2.2.2 _)
    | true => exact addLower (w.2.2.1 _) (w.2.2.2 _)
  | pointer l r il ir =>
    intro h
    have top : max (budget l) (budget r) ≤ d := h
    exact highLower hr (il ((le_max_left _ _).trans top)) (ir ((le_max_right _ _).trans top))
  | rule l r il ir =>
    intro h
    have top : max (budget l) (budget r) ≤ d := h
    exact lowLower (il ((le_max_left _ _).trans top)) (ir ((le_max_right _ _).trans top))

end FiniteGame

/-! Start every filter at zero. The omitted stationary prehistory can be
tracked exactly at each observation time. Neither the shift nor the
stationary memory has to be inverted. -/
section ColdStart

variable {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {J : ℕ}

def atTime (P : ShiftLaw H W) : ℕ → W →ₗ[ℝ] W
  | 0 => LinearMap.id
  | n+1 => (atTime P n).comp P.tick

lemma step_time (P : ShiftLaw H W) (n : ℕ) (v : W) :
    atTime P (n+1) v = atTime P n (P.tick v) := rfl

def time_inner_stmt : Prop :=
  ∀ (V U : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (P : ShiftLaw V U)
    (n : ℕ) (x y : U), ⟪atTime P n x, atTime P n y⟫ = ⟪x, y⟫

theorem time_inner : time_inner_stmt := by
  intro V U _ _ _ _ P n x y
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [step_time, step_time, ih, P.stationary]

lemma time_norm (P : ShiftLaw H W) (n : ℕ) (v : W) : ‖atTime P n v‖ = ‖v‖ := by
  have hi := time_inner H W P n v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hi
  nlinarith only [hi, norm_nonneg v, norm_nonneg (atTime P n v)]

def cold (P : ShiftLaw H W) (s r : ℝ) (f : H) : ℕ → W
  | 0 => 0
  | n+1 => r • cold P s r f n + s • atTime P n (P.read f)

def cold_identity_stmt : Prop :=
  ∀ (V U : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (P : ShiftLaw V U)
    (s r : ℝ) (f : V) (m : U), memory P s r f m →
    ∀ n, cold P s r f n = atTime P n m - (r^n) • m

theorem cold_identity : cold_identity_stmt := by
  intro V U _ _ _ _ P s r f m hm n
  induction n with
  | zero => simp [cold, atTime]
  | succ n ih =>
    rw [cold, ih, step_time, hm.1, map_add, map_smul, map_smul, smul_sub,
      smul_smul, pow_succ', sub_add_eq_add_sub]

def missingPast (r : Fin J → ℝ) (mem : Fin J → W) (i : ℕ) : W :=
  ∑ j, (r j ^ i) • mem j

def memory_tail_stmt : Prop :=
  ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (J : ℕ) (r : Fin J → ℝ) (mem : Fin J → U),
    (∀ j, 0 < r j) → (∀ j, r j < 1) →
    Tendsto (missingPast r mem) atTop (𝓝 0)

theorem memory_tail : memory_tail_stmt := by
  intro U _ _ J r mem hr hr'
  have t : ∀ j ∈ (Finset.univ : Finset (Fin J)), Tendsto
      (fun i : ℕ => (r j ^ i) • mem j) atTop (𝓝 (0:U)) := by
    intro j _
    simpa only [zero_smul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (hr j).le (hr' j)).smul
        (tendsto_const_nhds (x := mem j))
  simpa only [missingPast, Finset.sum_const_zero] using tendsto_finset_sum _ t

lemma tail_pair (P : ShiftLaw H W) (v : W) (z : ℕ → W)
    (hz : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun i => ⟪z i, atTime P i v⟫) atTop (𝓝 0) := by
  have bound : ∀ i, ‖⟪z i, atTime P i v⟫‖ ≤ ‖z i‖*‖v‖ := by
    intro i
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans_eq (by rw [time_norm])
  apply squeeze_zero_norm bound
  simpa only [norm_zero, zero_mul] using hz.norm.mul_const ‖v‖

def coldPrediction (P : ShiftLaw H W) (s : ℝ) (r : Fin J → ℝ)
    (h : H) (f : Fin J → H) (i : ℕ) : W :=
  atTime P i (P.read h) + ∑ j, cold P s (r j) (f j) i

def coldScore (P : ShiftLaw H W) (s ρ κ : ℝ) (r : Fin J → ℝ)
    (x h : H) (f : Fin J → H) (i : ℕ) : ℝ :=
  let b := coldPrediction P s r h f i
  ⟪b, atTime P (i+1) (P.read x) - ρ • atTime P i (P.read x)⟫/s - κ*⟪b,b⟫

def cold_score_limit_stmt : Prop :=
  ∀ (V U : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (P : ShiftLaw V U)
    (J : ℕ) (s ρ κ : ℝ) (r : Fin J → ℝ) (x h : V) (f : Fin J → V)
    (m : Fin J → U), (∀ j, 0 < r j) → (∀ j, r j < 1) →
    (∀ j, memory P s (r j) (f j) (m j)) →
    Tendsto (coldScore P s ρ κ r x h f) atTop (𝓝 (pathGain s ρ κ P x h m))

theorem cold_score_limit : cold_score_limit_stmt := by
  intro V U _ _ _ _ P J s ρ κ r x h f m hr hr' hm
  let z := missingPast r m
  let w := P.read h + ∑ j, m j
  let v := P.tick (P.read x) - ρ • P.read x
  have hz : Tendsto z atTop (𝓝 0) := memory_tail U J r m hr hr'
  have hv := tail_pair P v z hz
  have hw := tail_pair P w z hz
  have hz' : Tendsto (fun i => ⟪z i, z i⟫) atTop (𝓝 0) := by
    simpa only [inner_zero_right] using hz.inner (𝕜 := ℝ) hz
  have heq : coldScore P s ρ κ r x h f = fun i =>
      (⟪w,v⟫-⟪z i, atTime P i v⟫)/s -
        κ*(⟪w,w⟫-⟪z i,atTime P i w⟫-⟪z i,atTime P i w⟫+⟪z i,z i⟫) := by
    funext i
    have y : coldPrediction P s r h f i = atTime P i w - z i := by
      simp only [coldPrediction, w, z, missingPast, map_add, map_sum,
        fun j => cold_identity V U P s (r j) (f j) (m j) (hm j) i,
        Finset.sum_sub_distrib, add_sub_assoc]
    have d : atTime P (i+1) (P.read x) - ρ • atTime P i (P.read x) =
        atTime P i v := by
      unfold v
      rw [step_time, map_sub, map_smul]
    simp only [coldScore, y, d, inner_sub_left, inner_sub_right,
      time_inner V U P, real_inner_comm (z i) (atTime P i w)]
    ring
  rw [heq]
  have a := (hv.const_sub ⟪w,v⟫).div_const s
  have b := (((hw.const_sub ⟪w,w⟫).sub hw).add hz').const_mul κ
  simpa only [sub_zero, add_zero] using a.sub b

end ColdStart

/-! A partial integral on a path space. For a probability measure μ take
HasMean f a to mean that f is integrable with integral a. The laws below
apply only to functions for which a finite integral has been exhibited. -/
section PathExpectation

structure PathLaw (Ω : Type) where
  HasMean : (Ω → ℝ) → ℝ → Prop
  constant : ∀ c, HasMean (fun _ => c) c
  plus : ∀ {f g a b}, HasMean f a → HasMean g b →
    HasMean (fun w => f w + g w) (a+b)
  scale : ∀ c {f a}, HasMean f a → HasMean (fun w => c*f w) (c*a)
  monotone : ∀ {f g a b}, HasMean f a → HasMean g b →
    (∀ w, f w ≤ g w) → a ≤ b

variable {Ω : Type}

def unique_mean_stmt : Prop :=
  ∀ (S : Type) (E : PathLaw S) (f : S → ℝ) (a b : ℝ),
    E.HasMean f a → E.HasMean f b → a = b

theorem unique_mean : unique_mean_stmt := by
  intro S E f a b ha hb
  exact (E.monotone ha hb (fun _ => le_rfl)).antisymm (E.monotone hb ha (fun _ => le_rfl))

lemma PathLaw.minus (E : PathLaw Ω) {f g : Ω → ℝ} {a b : ℝ}
    (hf : E.HasMean f a) (hg : E.HasMean g b) :
    E.HasMean (fun w => f w - g w) (a-b) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using E.plus hf (E.scale (-1) hg)

lemma PathLaw.sum (E : PathLaw Ω) {I : Type} (s : Finset I)
    {f : I → Ω → ℝ} {v : I → ℝ} (hv : ∀ i, E.HasMean (f i) (v i)) :
    E.HasMean (fun w => ∑ i ∈ s, f i w) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using E.constant 0
  | @insert i t hi ih => simpa only [Finset.sum_insert hi] using E.plus (hv i) ih

-- The same log density is used in both expectations.
def exponential_test_stmt : Prop :=
  ∀ (S : Type) (E : PathLaw S) (z : S → ℝ) (a b : ℝ),
    E.HasMean z a → E.HasMean (fun w => Real.exp (z w)) b → b ≤ 1 → a ≤ 0

theorem exponential_test : exponential_test_stmt := by
  intro S E z a b ha hb ht
  have h := E.monotone (E.plus ha (E.constant 1)) hb (fun w => Real.add_one_le_exp (z w))
  linarith only [h,ht]

-- All finite observables and their products live on one probability space.
-- Represents u f means that the L² class of f is u.
structure Observables (E : PathLaw Ω) (W : Type) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] where
  Represents : W → (Ω → ℝ) → Prop
  zero : Represents 0 (fun _ => 0)
  plus : ∀ {x y f g}, Represents x f → Represents y g →
    Represents (x+y) (fun w => f w + g w)
  scale : ∀ (a : ℝ) {x f}, Represents x f → Represents (a • x) (fun w => a * f w)
  product : ∀ {x y f g}, Represents x f → Represents y g →
    E.HasMean (fun w => f w * g w) ⟪x,y⟫

variable {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {J : ℕ} {E : PathLaw Ω}

lemma Observables.minus (O : Observables E W) {x y : W} {f g : Ω → ℝ}
    (hx : O.Represents x f) (hy : O.Represents y g) :
    O.Represents (x-y) (fun w => f w - g w) := by
  simpa only [neg_one_smul, neg_one_mul, sub_eq_add_neg] using O.plus hx (O.scale (-1) hy)

lemma Observables.sum (O : Observables E W) {I : Type} (s : Finset I)
    {x : I → W} {g : I → Ω → ℝ} (h : ∀ i, O.Represents (x i) (g i)) :
    O.Represents (∑ i ∈ s, x i) (fun w => ∑ i ∈ s, g i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using O.zero
  | @insert i t hi ih => simpa only [Finset.sum_insert hi] using O.plus (h i) ih

abbrev PairState := ℝ × ℝ

def reading (Z : ℕ → Ω → PairState) (f : ℝ → ℝ) (i : ℕ) (w : Ω) : ℝ :=
  f (Z i w).1

def filterValue (s r : ℝ) (Z : ℕ → Ω → PairState) (f : ℝ → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | i+1 => fun w => r * filterValue s r Z f i w + s * reading Z f i w

def predictor (s : ℝ) (Z : ℕ → Ω → PairState) (r : Fin J → ℝ)
    (h : ℝ → ℝ) (f : Fin J → ℝ → ℝ) (i : ℕ) (w : Ω) : ℝ :=
  reading Z h i w + ∑ j, filterValue s (r j) Z (f j) i w

def visibleScore (s ρ κ : ℝ) (Z : ℕ → Ω → PairState) (r : Fin J → ℝ)
    (h : ℝ → ℝ) (f : Fin J → ℝ → ℝ) (i : ℕ) (w : Ω) : ℝ :=
  let b := predictor s Z r h f i w
  b * ((Z (i+1) w).1 - ρ * (Z i w).1)/s - κ*(b*b)

def observable_filter_stmt : Prop :=
  ∀ (S : Type) (Z Y : ℕ → S → PairState) (s r : ℝ) (f : ℝ → ℝ) (i : ℕ) (w v : S),
    (∀ k < i, (Z k w).1 = (Y k v).1) → filterValue s r Z f i w = filterValue s r Y f i v

theorem observable_filter : observable_filter_stmt := by
  intro S Z Y s r f i w v
  induction i with
  | zero => intros; rfl
  | succ i ih =>
    intro he
    have prev := ih fun k hk => he k (Nat.lt_succ_of_lt hk)
    simp only [filterValue, prev, reading, he i (Nat.lt_succ_self i)]

def predictable_stmt : Prop :=
  ∀ (S : Type) (J : ℕ) (s : ℝ) (r : Fin J → ℝ) (Z Y : ℕ → S → PairState)
    (h : ℝ → ℝ) (f : Fin J → ℝ → ℝ) (i : ℕ) (w v : S),
    (∀ k ≤ i, (Z k w).1 = (Y k v).1) → predictor s Z r h f i w = predictor s Y r h f i v

theorem predictable : predictable_stmt := by
  intro S J s r Z Y h f i w v he
  unfold predictor reading
  rw [he i le_rfl]
  congr 1
  exact Finset.sum_congr rfl fun j _ =>
    observable_filter S Z Y s (r j) (f j) i w v fun k hk => he k hk.le

def Matches (O : Observables E W) (P : ShiftLaw H W)
    (Z : ℕ → Ω → PairState) (g : H) (f : ℝ → ℝ) : Prop :=
  ∀ i, O.Represents (atTime P i (P.read g)) (reading Z f i)

lemma cold_readout (O : Observables E W) (P : ShiftLaw H W) (Z : ℕ → Ω → PairState)
    (s r : ℝ) (g : H) (f : ℝ → ℝ) (hf : Matches O P Z g f) (i : ℕ) :
    O.Represents (cold P s r g i) (filterValue s r Z f i) := by
  induction i with
  | zero => exact O.zero
  | succ i ih => exact O.plus (O.scale r ih) (O.scale s (hf i))

def expected_score_stmt : Prop :=
  ∀ (S V U : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (M : PathLaw S)
    (O : Observables M U) (P : ShiftLaw V U) (Z : ℕ → S → PairState)
    (J : ℕ) (s ρ κ : ℝ) (r : Fin J → ℝ) (x h : V) (f : Fin J → V)
    (b : ℝ → ℝ) (a : Fin J → ℝ → ℝ),
    Matches O P Z x id → Matches O P Z h b → (∀ j, Matches O P Z (f j) (a j)) →
    ∀ i, M.HasMean (visibleScore s ρ κ Z r b a i) (coldScore P s ρ κ r x h f i)

theorem expected_score : expected_score_stmt := by
  intro S V U _ _ _ _ M O P Z J s ρ κ r x h f b a hx hb ha i
  have hp : O.Represents (coldPrediction P s r h f i) (predictor s Z r b a i) :=
    O.plus (hb i) (O.sum Finset.univ (x := fun j => cold P s (r j) (f j) i)
      (g := fun j => filterValue s (r j) Z (a j) i)
      fun j => cold_readout O P Z s (r j) (f j) (a j) (ha j) i)
  have hd := O.minus (hx (i+1)) (O.scale ρ (hx i))
  have hi := M.minus (M.scale s⁻¹ (O.product hp hd)) (M.scale κ (O.product hp hp))
  change M.HasMean (fun w => predictor s Z r b a i w *
    ((Z (i+1) w).1 - ρ * (Z i w).1)/s - κ*(predictor s Z r b a i w *
      predictor s Z r b a i w)) _
  simpa only [coldScore, reading, id, div_eq_inv_mul] using hi

end PathExpectation

/-! The boundary terms have fixed marginal distributions. Neither the
memory nor the predictable multiplier gets to use these two functions. -/
section BoundaryTerms

variable {Ω : Type}

def logWeight (γ s : ℝ) (Z : ℕ → Ω → PairState)
    (enter exit cost : PairState → ℝ) (score : ℕ → Ω → ℝ) (n : ℕ) (w : Ω) : ℝ :=
  enter (Z 0 w) + exit (Z n w) +
    ∑ i ∈ Finset.range n, ((2*γ-1)*s*score i w - cost (Z i w))

-- n counts transitions between the n+1 intermediate points. The
-- unrestricted starting and terminal steps account for the extra two.
def WalkBound (E : PathLaw Ω) (γ s : ℝ) (Z : ℕ → Ω → PairState)
    (enter exit cost : PairState → ℝ) (score : ℕ → Ω → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ q ≤ 1, E.HasMean
    (fun w => Real.exp (logWeight γ s Z enter exit cost score n w +
      (5-7*γ)*s*((n:ℝ)+2))) q

def endpoint_inequality_stmt : Prop :=
  ∀ (S : Type) (M : PathLaw S) (γ s : ℝ) (Z : ℕ → S → PairState)
    (enter exit cost : PairState → ℝ) (Y : ℕ → S → ℝ)
    (u v C : ℝ) (a : ℕ → ℝ),
    M.HasMean (fun w => enter (Z 0 w)) u →
    (∀ i, M.HasMean (fun w => exit (Z i w)) v) →
    (∀ i, M.HasMean (fun w => cost (Z i w)) C) →
    (∀ i, M.HasMean (Y i) (a i)) → WalkBound M γ s Z enter exit cost Y →
    ∀ n : ℕ, 0 < n →
    (∑ i ∈ Finset.range n, ((2*γ-1)*s*a i - C + (5-7*γ)*s)) ≤
      -(u+v) - 2*(5-7*γ)*s

theorem endpoint_inequality : endpoint_inequality_stmt := by
  intro S M γ s Z enter exit cost Y u v C a hu hv hc ha hq n hn
  have hs := M.sum (Finset.range n)
    (f := fun i w => (2*γ-1)*s*Y i w - cost (Z i w))
    (v := fun i => (2*γ-1)*s*a i - C)
    (fun i => M.minus (M.scale _ (ha i)) (hc i))
  obtain ⟨q, hle, hm⟩ := hq n hn
  have h := exponential_test S M _ _ q
    (M.plus (M.plus (M.plus hu (hv n)) hs)
       (M.constant ((5-7*γ)*s*((n:ℝ)+2)))) hm hle
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith only [h]

-- A positive limiting drift contradicts a uniform upper bound on all
-- sufficiently long partial sums. No rate of convergence is required.
def drift_bound_stmt : Prop :=
  ∀ (a : ℕ → ℝ) (l K : ℝ), Tendsto a atTop (𝓝 l) →
    (∀ n : ℕ, 0 < n → ∑ i ∈ Finset.range n, a i ≤ K) → l ≤ 0

theorem drift_bound : drift_bound_stmt := by
  intro a l K hl hK
  by_contra! hp
  have hpos : 0 < l/2 := half_pos hp
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.eventually (Ioi_mem_nhds (half_lt_self hp)))
  change ∀ n ≥ N, l/2 < a n at hN
  have h : ∀ m : ℕ, (∑ i ∈ Finset.range N, a i) + m*(l/2) ≤
      ∑ i ∈ Finset.range (N+m), a i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, Finset.sum_range_succ, Nat.cast_succ]
      linarith only [ih, hN (N+m) (Nat.le_add_right _ _)]
  obtain ⟨m,hm⟩ := exists_nat_gt ((K - ∑ i ∈ Finset.range N, a i)/(l/2))
  have ht := (div_lt_iff₀ hpos).mp hm
  have hb := (h (m+1)).trans (hK _ (by omega))
  rw [Nat.cast_add, Nat.cast_one] at hb
  linarith only [ht,hb,hpos]

def expected_drift_stmt : Prop :=
  ∀ (S : Type) (M : PathLaw S) (γ s : ℝ) (Z : ℕ → S → PairState)
    (enter exit cost : PairState → ℝ) (Y : ℕ → S → ℝ)
    (u v C : ℝ) (a : ℕ → ℝ) (G : ℝ), 0 < s →
    M.HasMean (fun w => enter (Z 0 w)) u →
    (∀ i, M.HasMean (fun w => exit (Z i w)) v) →
    (∀ i, M.HasMean (fun w => cost (Z i w)) C) →
    (∀ i, M.HasMean (Y i) (a i)) → Tendsto a atTop (𝓝 G) →
    WalkBound M γ s Z enter exit cost Y → 5-7*γ ≤ C/s - (2*γ-1)*G

theorem expected_drift : expected_drift_stmt := by
  intro S M γ s Z enter exit cost Y u v C a G hs hu hv hc ha ht hq
  have h := drift_bound _ _ _
    (((ht.const_mul ((2*γ-1)*s)).sub_const C).add_const ((5-7*γ)*s))
    (endpoint_inequality S M γ s Z enter exit cost Y u v C a hu hv hc ha hq)
  rw [le_sub_iff_add_le, le_div_iff₀ hs]
  linarith only [h]

end BoundaryTerms

/-! Combine the finite test with the observed likelihood. The exponent of
the original calibration game occurs only through the external comparison
of path integrals. There are no existential score or moment sequences. -/
section WalkApplication

def walk_estimate_stmt : Prop :=
  ∀ (S V U : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (M : PathLaw S)
    (O : Observables M U) (P : ShiftLaw V U) (Z : ℕ → S → PairState)
    (J : ℕ) (γ s ρ κ D : ℝ) (r : Fin J → ℝ) (x h : V)
    (f p u : Fin J → V) (m : Fin J → U) (R : Fin J → V →ₗ[ℝ] V)
    (b : ℝ → ℝ) (a : Fin J → ℝ → ℝ)
    (enter exit cost : PairState → ℝ) (A B C : ℝ),
    1/2 ≤ γ → 0 < s → 0 < D → (∀ j, 0 < r j) → (∀ j, r j < 1) →
    sym P.Q → (∀ v, ⟪P.Q v,P.Q v⟫ ≤ ⟪v,v⟫) →
    (∀ j, memory P s (r j) (f j) (m j)) →
    (∀ j, resolvent P.Q (R j) s (r j)) →
    Matches O P Z x id → Matches O P Z h b → (∀ j, Matches O P Z (f j) (a j)) →
    M.HasMean (fun w => enter (Z 0 w)) A →
    (∀ i, M.HasMean (fun w => exit (Z i w)) B) →
    (∀ i, M.HasMean (fun w => cost (Z i w)) C) →
    WalkBound M γ s Z enter exit cost (visibleScore s ρ κ Z r b a) →
    5-7*γ ≤ C/s - (2*γ-1)*estimate s ρ κ D r P.Q f p u x h

theorem walk_estimate : walk_estimate_stmt := by
  intro S V U _ _ _ _ M O P Z J γ s ρ κ D r x h f p u m R b a enter exit cost A B C
    hγ hs hd hr hr' hq hn hm hv hx hb ha hA hB hC hW
  have ht := cold_score_limit V U P J s ρ κ r x h f m hr hr' hm
  have hp := expected_score S V U M O P Z J s ρ κ r x h f b a hx hb ha
  have hw := expected_drift S M γ s Z enter exit cost _ A B C _ _ hs hA hB hC hp ht hW
  have he := finite_test V U J s ρ κ D P x h r f p u m R hs hd hr hr' hq hn hm hv
  exact hw.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left he (by linarith only [hγ])))

def attenuate (s : ℝ) (j : Fin 2) : ℝ :=
  Real.exp (-((if j = 0 then 2 else 14 : ℝ)*s))

def smoothFactor (s : ℝ) : ℝ := (1 - Real.exp (-s)^2)/(2*s)
def baseTest (x : ℝ) := evaluate x 0 current
def filterTest (j : Fin 2) (x : ℝ) := evaluate x 0 (if j = 0 then slow else fast)

def reading_table_stmt : Prop :=
  ∀ (c d : ℝ), baseTest (c-d) = evaluate c d current ∧
    filterTest 0 (c-d) = evaluate c d slow ∧ filterTest 1 (c-d) = evaluate c d fast

theorem reading_table : reading_table_stmt := by
  intro c d
  obtain ⟨_,ha,_,hb,hc⟩ := line_policies c d
  obtain ⟨_,hd,_,he,hf⟩ := line_policies (c-d) 0
  have hn : (1 : Fin 2) ≠ 0 := by decide
  simp only [baseTest, filterTest, ite_true, if_neg hn, evaluate, ha, hb, hc, hd, he, hf,
    sub_zero, and_self]

def two_filter_bound_stmt : Prop :=
  ∀ (S V U : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (M : PathLaw S)
    (O : Observables M U) (P : ShiftLaw V U) (Z : ℕ → S → PairState)
    (γ s : ℝ) (x h : V) (f p u : Fin 2 → V) (m : Fin 2 → U) (R : Fin 2 → V →ₗ[ℝ] V)
    (enter exit cost : PairState → ℝ) (A B C : ℝ),
    1/2 ≤ γ → 0 < s → sym P.Q → (∀ v, ⟪P.Q v,P.Q v⟫ ≤ ⟪v,v⟫) →
    (∀ j, memory P s (attenuate s j) (f j) (m j)) →
    (∀ j, resolvent P.Q (R j) s (attenuate s j)) →
    Matches O P Z x id → Matches O P Z h baseTest →
    (∀ j, Matches O P Z (f j) (filterTest j)) →
    M.HasMean (fun w => enter (Z 0 w)) A →
    (∀ i, M.HasMean (fun w => exit (Z i w)) B) →
    (∀ i, M.HasMean (fun w => cost (Z i w)) C) →
    WalkBound M γ s Z enter exit cost
      (visibleScore s (Real.exp (-s)) (smoothFactor s) Z (attenuate s) baseTest filterTest) →
    5-7*γ ≤ C/s - (2*γ-1)*estimate s (Real.exp (-s)) (smoothFactor s) 4
      (attenuate s) P.Q f p u x h

theorem two_filter_bound : two_filter_bound_stmt := by
  intro S V U _ _ _ _ M O P Z γ s x h f p u m R enter exit cost A B C
    hγ hs hq hn hm hv hx hb ha hA hB hC hW
  have hlt : ∀ j, attenuate s j < 1 := by
    intro j
    apply Real.exp_lt_one_iff.mpr
    exact neg_neg_of_pos (mul_pos (by split <;> norm_num) hs)
  exact walk_estimate S V U M O P Z 2 γ s _ _ 4 (attenuate s) x h f p u m R
    baseTest filterTest enter exit cost A B C hγ hs (by norm_num)
    (fun _ => Real.exp_pos _) hlt hq hn hm hv hx hb ha hA hB hC hW

end WalkApplication

end

end CalibrationMemory

-- Public statement comparisons and dependency reports.
example : CalibrationMemory.convolution_stmt := CalibrationMemory.convolution
#print axioms CalibrationMemory.convolution
example : CalibrationMemory.trial_boundary_stmt := CalibrationMemory.trial_boundary
#print axioms CalibrationMemory.trial_boundary
example : CalibrationMemory.line_policies_stmt := CalibrationMemory.line_policies
#print axioms CalibrationMemory.line_policies
example : CalibrationMemory.generator_eval_stmt := CalibrationMemory.generator_eval
#print axioms CalibrationMemory.generator_eval
example : CalibrationMemory.residuals_stmt := CalibrationMemory.residuals
#print axioms CalibrationMemory.residuals
example : CalibrationMemory.slow_branch_stmt := CalibrationMemory.slow_branch
#print axioms CalibrationMemory.slow_branch
example : CalibrationMemory.fast_branch_stmt := CalibrationMemory.fast_branch
#print axioms CalibrationMemory.fast_branch
example : CalibrationMemory.integrand_stmt := CalibrationMemory.integrand
#print axioms CalibrationMemory.integrand
example : CalibrationMemory.integral_values_stmt := CalibrationMemory.integral_values
#print axioms CalibrationMemory.integral_values
example : CalibrationMemory.pi_interval_stmt := CalibrationMemory.pi_interval
#print axioms CalibrationMemory.pi_interval
example : CalibrationMemory.certificate_stmt := CalibrationMemory.certificate
#print axioms CalibrationMemory.certificate
example : CalibrationMemory.gain_range_stmt := CalibrationMemory.gain_range
#print axioms CalibrationMemory.gain_range
example : CalibrationMemory.margin_stmt := CalibrationMemory.margin
#print axioms CalibrationMemory.margin
example : CalibrationMemory.numeric_bound_stmt := CalibrationMemory.numeric_bound
#print axioms CalibrationMemory.numeric_bound
example : CalibrationMemory.step_positive_stmt := CalibrationMemory.step_positive
#print axioms CalibrationMemory.step_positive
example : CalibrationMemory.symmetric_inverse_stmt := CalibrationMemory.symmetric_inverse
#print axioms CalibrationMemory.symmetric_inverse
example : CalibrationMemory.lower_test_stmt := CalibrationMemory.lower_test
#print axioms CalibrationMemory.lower_test
example : CalibrationMemory.upper_test_stmt := CalibrationMemory.upper_test
#print axioms CalibrationMemory.upper_test
example : CalibrationMemory.polarized_stmt := CalibrationMemory.polarized
#print axioms CalibrationMemory.polarized
example : CalibrationMemory.two_tests_stmt := CalibrationMemory.two_tests
#print axioms CalibrationMemory.two_tests
example : CalibrationMemory.resolvent_solves_stmt := CalibrationMemory.resolvent_solves
#print axioms CalibrationMemory.resolvent_solves
example : CalibrationMemory.recursion_stmt := CalibrationMemory.recursion
#print axioms CalibrationMemory.recursion
example : CalibrationMemory.current_pair_stmt := CalibrationMemory.current_pair
#print axioms CalibrationMemory.current_pair
example : CalibrationMemory.mixed_pair_stmt := CalibrationMemory.mixed_pair
#print axioms CalibrationMemory.mixed_pair
example : CalibrationMemory.innovation_stmt := CalibrationMemory.innovation
#print axioms CalibrationMemory.innovation
example : CalibrationMemory.score_expansion_stmt := CalibrationMemory.score_expansion
#print axioms CalibrationMemory.score_expansion
example : CalibrationMemory.remove_q_stmt := CalibrationMemory.remove_q
#print axioms CalibrationMemory.remove_q
example : CalibrationMemory.ordered_pairs_stmt := CalibrationMemory.ordered_pairs
#print axioms CalibrationMemory.ordered_pairs
example : CalibrationMemory.gain_exact_stmt := CalibrationMemory.gain_exact
#print axioms CalibrationMemory.gain_exact
example : CalibrationMemory.finite_test_stmt := CalibrationMemory.finite_test
#print axioms CalibrationMemory.finite_test
example : CalibrationMemory.alternating_laws_stmt := CalibrationMemory.alternating_laws
#print axioms CalibrationMemory.alternating_laws
example : CalibrationMemory.alternating_gain_stmt := CalibrationMemory.alternating_gain
#print axioms CalibrationMemory.alternating_gain
example : CalibrationMemory.cost_bound_stmt := CalibrationMemory.cost_bound
#print axioms CalibrationMemory.cost_bound
example : CalibrationMemory.cost_integrand_stmt := CalibrationMemory.cost_integrand
#print axioms CalibrationMemory.cost_integrand
example : CalibrationMemory.c_derivative_stmt := CalibrationMemory.c_derivative
#print axioms CalibrationMemory.c_derivative
example : CalibrationMemory.d_derivative_stmt := CalibrationMemory.d_derivative
#print axioms CalibrationMemory.d_derivative
example : CalibrationMemory.energy_table_stmt := CalibrationMemory.energy_table
#print axioms CalibrationMemory.energy_table
example : CalibrationMemory.tilt_nonzero_stmt := CalibrationMemory.tilt_nonzero
#print axioms CalibrationMemory.tilt_nonzero
example : CalibrationMemory.record_single_stmt := CalibrationMemory.record_single
#print axioms CalibrationMemory.record_single
example : CalibrationMemory.record_up_stmt := CalibrationMemory.record_up
#print axioms CalibrationMemory.record_up
example : CalibrationMemory.record_down_stmt := CalibrationMemory.record_down
#print axioms CalibrationMemory.record_down
example : CalibrationMemory.record_join_stmt := CalibrationMemory.record_join
#print axioms CalibrationMemory.record_join
example : CalibrationMemory.ties_replace_stmt := CalibrationMemory.ties_replace
#print axioms CalibrationMemory.ties_replace
example : CalibrationMemory.exact_merge_stmt := CalibrationMemory.exact_merge
#print axioms CalibrationMemory.exact_merge
example : CalibrationMemory.rounded_merge_stmt := CalibrationMemory.rounded_merge
#print axioms CalibrationMemory.rounded_merge
example : CalibrationMemory.exact_flatten_stmt := CalibrationMemory.exact_flatten
#print axioms CalibrationMemory.exact_flatten
example : CalibrationMemory.tree_accuracy_stmt := CalibrationMemory.tree_accuracy
#print axioms CalibrationMemory.tree_accuracy
example : CalibrationMemory.scan_accuracy_stmt := CalibrationMemory.scan_accuracy
#print axioms CalibrationMemory.scan_accuracy
example : CalibrationMemory.finite_grid_stmt := CalibrationMemory.finite_grid
#print axioms CalibrationMemory.finite_grid
example : CalibrationMemory.geometric_bound_stmt := CalibrationMemory.geometric_bound
#print axioms CalibrationMemory.geometric_bound
example : CalibrationMemory.relative_error_stmt := CalibrationMemory.relative_error
#print axioms CalibrationMemory.relative_error
example : CalibrationMemory.exponent_cost_stmt := CalibrationMemory.exponent_cost
#print axioms CalibrationMemory.exponent_cost
example : CalibrationMemory.minimax_accuracy_stmt := CalibrationMemory.minimax_accuracy
#print axioms CalibrationMemory.minimax_accuracy
example : CalibrationMemory.time_inner_stmt := CalibrationMemory.time_inner
#print axioms CalibrationMemory.time_inner
example : CalibrationMemory.cold_identity_stmt := CalibrationMemory.cold_identity
#print axioms CalibrationMemory.cold_identity
example : CalibrationMemory.memory_tail_stmt := CalibrationMemory.memory_tail
#print axioms CalibrationMemory.memory_tail
example : CalibrationMemory.cold_score_limit_stmt := CalibrationMemory.cold_score_limit
#print axioms CalibrationMemory.cold_score_limit
example : CalibrationMemory.unique_mean_stmt := CalibrationMemory.unique_mean
#print axioms CalibrationMemory.unique_mean
example : CalibrationMemory.exponential_test_stmt := CalibrationMemory.exponential_test
#print axioms CalibrationMemory.exponential_test
example : CalibrationMemory.observable_filter_stmt := CalibrationMemory.observable_filter
#print axioms CalibrationMemory.observable_filter
example : CalibrationMemory.predictable_stmt := CalibrationMemory.predictable
#print axioms CalibrationMemory.predictable
example : CalibrationMemory.expected_score_stmt := CalibrationMemory.expected_score
#print axioms CalibrationMemory.expected_score
example : CalibrationMemory.endpoint_inequality_stmt := CalibrationMemory.endpoint_inequality
#print axioms CalibrationMemory.endpoint_inequality
example : CalibrationMemory.drift_bound_stmt := CalibrationMemory.drift_bound
#print axioms CalibrationMemory.drift_bound
example : CalibrationMemory.expected_drift_stmt := CalibrationMemory.expected_drift
#print axioms CalibrationMemory.expected_drift
example : CalibrationMemory.walk_estimate_stmt := CalibrationMemory.walk_estimate
#print axioms CalibrationMemory.walk_estimate
example : CalibrationMemory.reading_table_stmt := CalibrationMemory.reading_table
#print axioms CalibrationMemory.reading_table
example : CalibrationMemory.two_filter_bound_stmt := CalibrationMemory.two_filter_bound
#print axioms CalibrationMemory.two_filter_bound

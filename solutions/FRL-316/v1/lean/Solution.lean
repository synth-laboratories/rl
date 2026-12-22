import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.WithBot
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false

namespace FrontierRL.LUCB316.Path

-- Rewards are read in zero-based stream order.
def heads (stream : ℕ → Bool) (u : ℕ) : ℕ :=
  ((Finset.range u).filter fun i => stream i = true).card

noncomputable def empirical (streams : Fin 3 → ℕ → Bool) (counts : Fin 3 → ℕ) (i : Fin 3) : ℝ :=
  (heads (streams i) (counts i) : ℝ) / (counts i : ℝ)

noncomputable def logArgument (r : ℕ) : ℝ := 15 * (r : ℝ) ^ 4 / 2

noncomputable def logFactor (r : ℕ) : ℝ := Real.log (logArgument r)

noncomputable def radius (u r : ℕ) : ℝ := Real.sqrt (logFactor r / (2 * (u : ℝ)))

noncomputable def lower (streams : Fin 3 → ℕ → Bool) (counts : Fin 3 → ℕ) (r : ℕ) (i : Fin 3) : ℝ :=
  empirical streams counts i - radius (counts i) r

noncomputable def upper (streams : Fin 3 → ℕ → Bool) (counts : Fin 3 → ℕ) (r : ℕ) (i : Fin 3) : ℝ :=
  empirical streams counts i + radius (counts i) r

def zeroPrefix (stream : ℕ → Bool) (m : ℕ) : Prop :=
  ∀ i, i < m → stream i = false

def fairPrefix (stream : ℕ → Bool) (T : ℕ) : Prop :=
  ∀ u, 1 ≤ u → u ≤ T → 0 < heads stream u ∧
    |(heads stream u : ℝ) - (u : ℝ) / 2| ≤ Real.sqrt (u : ℝ)

-- Virtual continuation ignores the stopping test, so the literal stopped
-- algorithm is the prefix ending at the first true stopping test.
structure Trace (streams : Fin 3 → ℕ → Bool) where
  counts : ℕ → Fin 3 → ℕ
  h : ℕ → Fin 3
  l : ℕ → Fin 3
  init : ∀ i, counts 4 i = 1
  leaderMax : ∀ r i, 4 ≤ r → empirical streams (counts r) i ≤ empirical streams (counts r) (h r)
  challengerDistinct : ∀ r, 4 ≤ r → l r ≠ h r
  challengerMax : ∀ r i, 4 ≤ r → i ≠ h r →
    upper streams (counts r) r i ≤ upper streams (counts r) r (l r)
  step : ∀ r i, 4 ≤ r → counts (r + 1) i =
    counts r i + (if i = h r ∨ i = l r then 1 else 0)

def stopped {streams : Fin 3 → ℕ → Bool} (trace : Trace streams) (r : ℕ) : Prop :=
  upper streams (trace.counts r) r (trace.l r) < lower streams (trace.counts r) r (trace.h r)

def invariant {streams : Fin 3 → ℕ → Bool} (trace : Trace streams) (m r : ℕ) : Prop :=
  (∀ i, 0 < trace.counts r i ∧ trace.counts r i ≤ r) ∧ trace.counts r 0 ≤ m

private theorem headsOfZeros {stream : ℕ → Bool} {m u : ℕ}
    (hz : zeroPrefix stream m) (hu : u ≤ m) : heads stream u = 0 := by
  unfold heads
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro i hi
  have him : i < m := lt_of_lt_of_le (Finset.mem_range.mp hi) hu
  simp [hz i him]

private theorem logLower {r : ℕ} (hr : 4 ≤ r) : 2 ≤ logFactor r := by
  have hrR : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have harg : (16 : ℝ) ≤ logArgument r := by
    unfold logArgument
    calc
      (16 : ℝ) ≤ 15 * (4 : ℝ) ^ 4 / 2 := by norm_num
      _ ≤ 15 * (r : ℝ) ^ 4 / 2 := by gcongr
  have htwo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have htwo' : (1 / 2 : ℝ) ≤ Real.log 2 := by norm_num at htwo ⊢; exact htwo
  have hpow : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    calc
      Real.log (16 : ℝ) = Real.log ((2 : ℝ) ^ (4 : ℕ)) := by norm_num
      _ = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
  unfold logFactor
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 16) harg
  rw [hpow] at hlog
  linarith

private theorem logMonotone {r T : ℕ} (hr : 4 ≤ r) (hT : r ≤ T) : logFactor r ≤ logFactor T := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hT' : (r : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  unfold logFactor
  apply Real.log_le_log
  · unfold logArgument; positivity
  · unfold logArgument; gcongr

private theorem radiusScale {u r : ℕ} (hu : 0 < u) (hr : 4 ≤ r) :
    Real.sqrt (u : ℝ) / (u : ℝ) ≤ radius u r := by
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hLog := logLower hr
  have hs : (Real.sqrt (u : ℝ) / (u : ℝ)) ^ 2 = 1 / (u : ℝ) := by
    rw [div_pow, Real.sq_sqrt huR.le]
    field_simp
  unfold radius
  apply Real.le_sqrt_of_sq_le
  rw [hs]
  have hden : 0 < 2 * (u : ℝ) := by positivity
  calc
    (1 : ℝ) / (u : ℝ) = 2 / (2 * (u : ℝ)) := by field_simp
    _ ≤ logFactor r / (2 * (u : ℝ)) := (div_le_div_iff_of_pos_right hden).mpr hLog

private theorem fairBounds {streams : Fin 3 → ℕ → Bool} {counts : Fin 3 → ℕ} {T r : ℕ}
    (i : Fin 3) (hf : fairPrefix (streams i) T) (hu : 0 < counts i)
    (huT : counts i ≤ T) (hr : 4 ≤ r) :
    lower streams counts r i ≤ 1 / 2 ∧ 1 / 2 ≤ upper streams counts r i := by
  have huR : (0 : ℝ) < counts i := by exact_mod_cast hu
  have hdev := (hf (counts i) hu huT).2
  have habs := abs_le.mp hdev
  have hrad := radiusScale hu hr
  have hupper := (div_le_div_iff_of_pos_right huR).2 habs.2
  have hlower := (div_le_div_iff_of_pos_right huR).2 habs.1
  have hhalf : ((counts i : ℝ) / 2) / (counts i : ℝ) = 1 / 2 := by field_simp
  rw [sub_div, hhalf] at hupper hlower
  rw [neg_div] at hlower
  unfold lower upper empirical
  constructor <;> linarith

private theorem fairPositive {streams : Fin 3 → ℕ → Bool} {counts : Fin 3 → ℕ} {T : ℕ}
    (i : Fin 3) (hf : fairPrefix (streams i) T) (hu : 0 < counts i) (huT : counts i ≤ T) :
    0 < empirical streams counts i := by
  have hheads := (hf (counts i) hu huT).1
  have hheadsR : (0 : ℝ) < heads (streams i) (counts i) := by exact_mod_cast hheads
  have huR : (0 : ℝ) < counts i := by exact_mod_cast hu
  unfold empirical
  positivity

private theorem cappedRadius {m r T : ℕ} (hm : 2 ≤ m) (hr : 4 ≤ r) (hT : r ≤ T)
    (hlarge : 2 * logFactor T + 1 < (m : ℝ)) : radius m r < 1 / 2 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlog := logMonotone hr hT
  unfold radius
  apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 2)).2
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).2
  linarith

-- The conclusion includes the two decisions which prevent further best-arm pulls,
-- and the exact negation of LUCB1's strict stopping test.
theorem checkedRound {streams : Fin 3 → ℕ → Bool} (trace : Trace streams)
    {m T r : ℕ} (hm : 2 ≤ m) (hlarge : 2 * logFactor T + 1 < (m : ℝ))
    (hzeros : zeroPrefix (streams 0) m)
    (hfair : ∀ i : Fin 3, i ≠ 0 → fairPrefix (streams i) T)
    (hr : 4 ≤ r) (hrT : r ≤ T) (hinv : invariant trace m r) :
    trace.h r ≠ 0 ∧ (trace.counts r 0 = m → trace.l r ≠ 0) ∧
      lower streams (trace.counts r) r (trace.h r) ≤ upper streams (trace.counts r) r (trace.l r) := by
  have hzero : empirical streams (trace.counts r) 0 = 0 := by
    unfold empirical
    rw [headsOfZeros hzeros hinv.2, Nat.cast_zero, zero_div]
  have hone : (1 : Fin 3) ≠ 0 := by decide
  have hpos := fairPositive (1 : Fin 3) (hfair 1 hone) (hinv.1 1).1 ((hinv.1 1).2.trans hrT)
  have hnot : trace.h r ≠ 0 := by
    intro heq
    have hmax := trace.leaderMax r 1 hr
    rw [heq, hzero] at hmax
    exact (not_le_of_gt hpos) hmax
  have hlead := fairBounds (trace.h r) (hfair (trace.h r) hnot)
    (hinv.1 (trace.h r)).1 ((hinv.1 (trace.h r)).2.trans hrT) hr
  let j : Fin 3 := if trace.h r = 1 then 2 else 1
  have hjzero : j ≠ 0 := by
    dsimp [j]
    split <;> decide
  have hjneq : j ≠ trace.h r := by
    dsimp [j]
    split
    · rename_i hj
      rw [hj]
      decide
    · rename_i hj
      exact Ne.symm hj
  have hother := fairBounds j (hfair j hjzero) (hinv.1 j).1 ((hinv.1 j).2.trans hrT) hr
  have hcompetitor := hother.2.trans (trace.challengerMax r j hr hjneq)
  refine ⟨hnot, ?_, hlead.1.trans hcompetitor⟩
  intro heq hlzero
  have hcap := cappedRadius hm hr hrT hlarge
  rw [hlzero] at hcompetitor
  unfold upper at hcompetitor
  rw [hzero, heq, zero_add] at hcompetitor
  exact (not_le_of_gt hcap) hcompetitor

-- For every admissible trace, each successive decision before T preserves the
-- sample cap on arm zero and the stopping inequality is false.
theorem checkedPathwise {streams : Fin 3 → ℕ → Bool} (trace : Trace streams)
    {m T : ℕ} (hm : 2 ≤ m) (hlarge : 2 * logFactor T + 1 < (m : ℝ))
    (hzeros : zeroPrefix (streams 0) m)
    (hfair : ∀ i : Fin 3, i ≠ 0 → fairPrefix (streams i) T) :
    ∀ r, 4 ≤ r → r ≤ T → invariant trace m r ∧
      lower streams (trace.counts r) r (trace.h r) ≤ upper streams (trace.counts r) r (trace.l r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr hrT
    have hinv : invariant trace m r := by
      by_cases hbase : r = 4
      · subst r
        constructor
        · intro i
          rw [trace.init i]
          decide
        · rw [trace.init 0]
          omega
      · have hprev : 4 ≤ r - 1 := by omega
        have hprevT : r - 1 ≤ T := by omega
        have hprevr : r - 1 < r := by omega
        have hsucc : r - 1 + 1 = r := by omega
        have hstate := (ih (r - 1) hprevr hprev hprevT).1
        have hround := checkedRound trace hm hlarge hzeros hfair hprev hprevT hstate
        constructor
        · intro i
          have hstep := trace.step (r - 1) i hprev
          rw [hsucc] at hstep
          rw [hstep]
          have hi := hstate.1 i
          split <;> omega
        · have hstep := trace.step (r - 1) 0 hprev
          rw [hsucc] at hstep
          rw [hstep]
          have hcap := hstate.2
          by_cases hbound : trace.counts (r - 1) 0 = m
          · have hl := hround.2.1 hbound
            have hh := hround.1
            simp [Ne.symm hh, Ne.symm hl, hbound]
          · split <;> omega
    exact ⟨hinv, (checkedRound trace hm hlarge hzeros hfair hr hrT hinv).2.2⟩

end FrontierRL.LUCB316.Path

namespace FrontierRL.LUCB316.Path

private noncomputable def maximizers (candidates : Finset (Fin 3)) (score : Fin 3 → ℝ) :
    Finset (Fin 3) := by
  classical
  exact candidates.filter (fun i => ∀ j ∈ candidates, score j ≤ score i)

private theorem maximizersNonempty (candidates : Finset (Fin 3)) (score : Fin 3 → ℝ)
    (hn : candidates.Nonempty) : (maximizers candidates score).Nonempty := by
  classical
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image candidates score hn
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, hmax⟩⟩

-- Ties are resolved by the smallest label in the finite maximizing set.
private noncomputable def chooseMax (candidates : Finset (Fin 3)) (score : Fin 3 → ℝ)
    (hn : candidates.Nonempty) : Fin 3 :=
  (maximizers candidates score).min' (maximizersNonempty candidates score hn)

private theorem chooseMaxSpec (candidates : Finset (Fin 3)) (score : Fin 3 → ℝ)
    (hn : candidates.Nonempty) :
    chooseMax candidates score hn ∈ candidates ∧
    ∀ i ∈ candidates, score i ≤ score (chooseMax candidates score hn) := by
  classical
  have h := Finset.min'_mem (maximizers candidates score) (maximizersNonempty candidates score hn)
  exact Finset.mem_filter.mp h

private theorem competitorsNonempty (leader : Fin 3) : (Finset.univ.erase leader).Nonempty := by
  let other : Fin 3 := if leader = 0 then 1 else 0
  refine ⟨other, ?_⟩
  rw [Finset.mem_erase]
  refine ⟨?_, Finset.mem_univ _⟩
  dsimp [other]
  split
  · rename_i h
    rw [h]
    decide
  · rename_i h
    exact Ne.symm h

-- A deterministic maximizing selection is made from each finite set. The
-- construction is mathematical (noncomputable over arbitrary exact reals).
noncomputable def chooseLeader (streams : Fin 3 → ℕ → Bool) (counts : Fin 3 → ℕ) : Fin 3 :=
  chooseMax Finset.univ (empirical streams counts) (by simp)

noncomputable def chooseChallenger (streams : Fin 3 → ℕ → Bool) (counts : Fin 3 → ℕ)
    (r : ℕ) : Fin 3 :=
  chooseMax (Finset.univ.erase (chooseLeader streams counts)) (upper streams counts r)
    (competitorsNonempty (chooseLeader streams counts))

private theorem leaderSpec (streams : Fin 3 → ℕ → Bool) (counts : Fin 3 → ℕ) (i : Fin 3) :
    empirical streams counts i ≤ empirical streams counts (chooseLeader streams counts) :=
  (chooseMaxSpec Finset.univ (empirical streams counts) (by simp)).2 i (Finset.mem_univ i)

private theorem challengerSpec (streams : Fin 3 → ℕ → Bool) (counts : Fin 3 → ℕ) (r : ℕ) :
    chooseChallenger streams counts r ≠ chooseLeader streams counts ∧
    ∀ i, i ≠ chooseLeader streams counts →
      upper streams counts r i ≤ upper streams counts r (chooseChallenger streams counts r) := by
  have hs := chooseMaxSpec (Finset.univ.erase (chooseLeader streams counts)) (upper streams counts r)
    (competitorsNonempty (chooseLeader streams counts))
  constructor
  · exact (Finset.mem_erase.mp hs.1).1
  · intro i hi
    exact hs.2 i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)

-- One sample of each arm has already been consumed. k counts elapsed paired
-- decisions since the initial round 4, independently of whether a stopping test
-- would have halted the real execution.
noncomputable def virtualCounts (streams : Fin 3 → ℕ → Bool) : ℕ → Fin 3 → ℕ
  | 0 => fun _ => 1
  | k + 1 => fun i =>
    let c := virtualCounts streams k
    c i + (if i = chooseLeader streams c ∨ i = chooseChallenger streams c (k + 4) then 1 else 0)

-- A concrete total trace, defined for every triple of streams; its first stop
-- is precisely the strict test from the original algorithm.
noncomputable def makeTrace (streams : Fin 3 → ℕ → Bool) : Trace streams where
  counts r := virtualCounts streams (r - 4)
  h r := chooseLeader streams (virtualCounts streams (r - 4))
  l r := chooseChallenger streams (virtualCounts streams (r - 4)) r
  init i := by simp [virtualCounts]
  leaderMax r i _ := leaderSpec streams (virtualCounts streams (r - 4)) i
  challengerDistinct r _ := (challengerSpec streams (virtualCounts streams (r - 4)) r).1
  challengerMax r i _ := (challengerSpec streams (virtualCounts streams (r - 4)) r).2 i
  step r i hr := by
    have hk : r + 1 - 4 = (r - 4) + 1 := by omega
    have hr' : r - 4 + 4 = r := by omega
    rw [hk, virtualCounts, hr']

-- The stopping round, if one exists, is the least valid round satisfying the
-- strict stopping criterion. This definition allows a virtual run forever.
noncomputable def stopRound {streams : Fin 3 → ℕ → Bool} (trace : Trace streams) : WithTop ℕ := by
  classical
  exact if hex : ∃ r, 4 ≤ r ∧ stopped trace r then (Nat.find hex : WithTop ℕ) else ⊤

theorem checkedStopBeyond {streams : Fin 3 → ℕ → Bool} (trace : Trace streams)
    {m T : ℕ} (hm : 2 ≤ m) (hlarge : 2 * logFactor T + 1 < (m : ℝ))
    (hzeros : zeroPrefix (streams 0) m)
    (hfair : ∀ i : Fin 3, i ≠ 0 → fairPrefix (streams i) T) :
    (T : WithTop ℕ) < stopRound trace := by
  classical
  unfold stopRound
  split
  · rename_i hex
    have hmin := Nat.find_spec hex
    have hnat : T < Nat.find hex := by
      by_contra hn
      have hle : Nat.find hex ≤ T := le_of_not_gt hn
      have hnonstop := (checkedPathwise trace hm hlarge hzeros hfair (Nat.find hex) hmin.1 hle).2
      exact (not_lt_of_ge hnonstop) hmin.2
    exact WithTop.coe_lt_coe.mpr hnat
  · exact WithTop.coe_lt_top T

end FrontierRL.LUCB316.Path

namespace FrontierRL.LUCB.Count

open Finset
open scoped BigOperators

def horizon (m : ℕ) : ℕ := m * (m + 1)

def heads (w : Finset ℕ) (u : ℕ) : ℕ := (w.filter (fun i => i < u)).card

theorem heads_eq_range (w : Finset ℕ) (u : ℕ) :
    heads w u = ((range u).filter (fun i => i ∈ w)).card := by
  unfold heads
  congr 1
  ext i
  simp [and_comm]

def good (m : ℕ) (w : Finset ℕ) : Prop :=
  (∀ i ∈ w, i < horizon m) ∧ 0 ∈ w ∧ 2 * w.card = horizon m ∧
    ∀ u : ℕ, 1 ≤ u → u ≤ horizon m →
      |(heads w u : ℝ) - (u : ℝ) / 2| ≤ Real.sqrt (u : ℝ)

def block (m : ℕ) : Finset (Finset ℕ) :=
  (Ico (horizon m) (horizon (m+1))).powersetCard (m+1)

theorem horizon_step (m : ℕ) : horizon (m+1) = horizon m + 2*(m+1) := by
  unfold horizon
  ring

theorem block_support {m : ℕ} {v : Finset ℕ} (hv : v ∈ block m) :
    (∀ i ∈ v, horizon m ≤ i ∧ i < horizon (m+1)) ∧ v.card = m+1 := by
  unfold block at hv
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hv
  exact ⟨fun i hi => mem_Ico.mp (hsub hi),hcard⟩

theorem block_card (m : ℕ) : (block m).card = (2 * (m+1)).choose (m+1) := by
  rw [block, card_powersetCard, Nat.card_Ico, horizon_step, Nat.add_sub_cancel_left]

theorem append_disjoint {m : ℕ} {w v : Finset ℕ} (hw : good m w) (hv : v ∈ block m) :
    Disjoint w v := by
  apply disjoint_left.mpr
  intro i hiw hiv
  exact (Nat.not_lt_of_ge ((block_support hv).1 i hiv).1) (hw.1 i hiw)

theorem append_good {m : ℕ} (hm : 1 ≤ m) {w v : Finset ℕ}
    (hw : good m w) (hv : v ∈ block m) : good (m+1) (w ∪ v) := by
  have hvs := (block_support hv).1
  have hvc := (block_support hv).2
  have hd := append_disjoint hw hv
  rw [good]
  refine ⟨?_, mem_union_left _ hw.2.1, ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi | hi
    · have hi' := hw.1 i hi
      rw [horizon_step]
      omega
    · exact (hvs i hi).2
  · rw [card_union_of_disjoint hd, hvc, horizon_step]
    have hhalf := hw.2.2.1
    omega
  · intro u hu hT
    by_cases ha : u ≤ horizon m
    · have hprefix : heads (w ∪ v) u = heads w u := by
        unfold heads
        congr 1
        ext i
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hi | hi, hit⟩
          · exact ⟨hi,hit⟩
          · have hh := (hvs i hi).1
            omega
        · exact fun h => ⟨Or.inl h.1,h.2⟩
      rw [hprefix]
      exact hw.2.2.2 u hu ha
    · have huA : horizon m ≤ u := by omega
      have hprefix : heads (w ∪ v) u = w.card + heads v u := by
        have hfw : w.filter (fun i => i < u) = w := by
          apply filter_eq_self.mpr
          intro i hi
          exact (hw.1 i hi).trans_le huA
        have hfd : Disjoint (w.filter (fun i => i < u)) (v.filter (fun i => i < u)) :=
          hd.mono (filter_subset _ _) (filter_subset _ _)
        unfold heads
        rw [filter_union, card_union_of_disjoint hfd, hfw]
      have hcBound : heads v u ≤ m+1 := by
        unfold heads
        rw [← hvc]
        exact card_filter_le _ _
      have hcPrefix : heads v u ≤ u - horizon m := by
        unfold heads
        rw [← Nat.card_Ico]
        apply card_le_card
        intro i hi
        obtain ⟨hiv,hiu⟩ := mem_filter.mp hi
        exact mem_Ico.mpr ⟨(hvs i hiv).1,hiu⟩
      have hcTail : (v.filter (fun i => ¬ i < u)).card ≤ horizon (m+1) - u := by
        rw [← Nat.card_Ico]
        apply card_le_card
        intro i hi
        obtain ⟨hiv,hiu⟩ := mem_filter.mp hi
        exact mem_Ico.mpr ⟨Nat.le_of_not_gt hiu,(hvs i hiv).2⟩
      have hcSum : heads v u + (v.filter (fun i => ¬ i < u)).card = m+1 := by
        unfold heads
        rw [filter_card_add_filter_neg_card_eq_card, hvc]
      have hstep := horizon_step m
      have hhalf := hw.2.2.1
      have hp := hprefix
      have hn₁ : 2 * heads (w ∪ v) u ≤ u + (m+1) := by omega
      have hn₂ : u ≤ 2 * heads (w ∪ v) u + (m+1) := by omega
      have hr₁ : 2 * (heads (w ∪ v) u : ℝ) ≤ (u : ℝ) + ((m:ℝ)+1) := by exact_mod_cast hn₁
      have hr₂ : (u : ℝ) ≤ 2 * (heads (w ∪ v) u : ℝ) + ((m:ℝ)+1) := by exact_mod_cast hn₂
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have huR : (horizon m : ℝ) ≤ u := by exact_mod_cast huA
      have huPoly : (m : ℝ) * ((m : ℝ)+1) ≤ u := by simpa [horizon] using huR
      have hsq : (((m : ℝ)+1)/2)^2 ≤ u := by
        nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)-1 by linarith) (show 0 ≤ (m:ℝ)+1 by linarith)]
      have hsqrt : ((m : ℝ)+1)/2 ≤ Real.sqrt (u:ℝ) := by
        have hsqroot := Real.sq_sqrt (show 0 ≤ (u:ℝ) by positivity)
        nlinarith [Real.sqrt_nonneg (u:ℝ)]
      apply abs_le.mpr
      constructor <;> linarith

def joinWords (s : Finset ℕ × Finset ℕ) : Finset ℕ := s.1 ∪ s.2

theorem join_injective {m : ℕ} {F : Finset (Finset ℕ)}
    (hF : ∀ w ∈ F, good m w) : Set.InjOn joinWords (F ×ˢ block m : Finset (Finset ℕ × Finset ℕ)) := by
  intro a ha b hb hab
  have ha' := mem_product.mp ha
  have hb' := mem_product.mp hb
  have hwa := (hF a.1 ha'.1).1
  have hwb := (hF b.1 hb'.1).1
  have hva := (block_support ha'.2).1
  have hvb := (block_support hb'.2).1
  have hleft (w v : Finset ℕ) (hw : ∀ i ∈ w, i < horizon m)
      (hv : ∀ i ∈ v, horizon m ≤ i ∧ i < horizon (m+1)) :
      (w ∪ v).filter (fun i => i < horizon m) = w := by
    ext i
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hi | hi,hir⟩
      · exact hi
      · exact False.elim ((Nat.not_lt_of_ge (hv i hi).1) hir)
    · intro hi
      exact ⟨Or.inl hi,hw i hi⟩
  have hright (w v : Finset ℕ) (hw : ∀ i ∈ w, i < horizon m)
      (hv : ∀ i ∈ v, horizon m ≤ i ∧ i < horizon (m+1)) :
      (w ∪ v).filter (fun i => horizon m ≤ i) = v := by
    ext i
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hi | hi,hir⟩
      · exact False.elim ((Nat.not_lt_of_ge hir) (hw i hi))
      · exact hi
    · intro hi
      exact ⟨Or.inr hi,(hv i hi).1⟩
  unfold joinWords at hab
  apply Prod.ext
  · rw [← hleft a.1 a.2 hwa hva, ← hleft b.1 b.2 hwb hvb, hab]
  · rw [← hright a.1 a.2 hwa hva, ← hright b.1 b.2 hwb hvb, hab]

theorem first_good : good 1 ({0} : Finset ℕ) := by
  simp only [good, horizon, Nat.reduceAdd, Nat.reduceMul, mem_singleton, card_singleton,
    true_and, forall_eq]
  refine ⟨by omega, ?_⟩
  intro u hu hT
  have h : u = 1 ∨ u = 2 := by omega
  rcases h with h | h <;> subst u <;> norm_num [heads, filter_singleton]

theorem strong_count (m : ℕ) (hm : 1 ≤ m) : ∃ F : Finset (Finset ℕ),
    (∀ w ∈ F, good m w) ∧ 2^(horizon m) ≤ F.card * (4*m+2)^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hzero : m = 0
    · subst m
      refine ⟨{{0}}, ?_, ?_⟩
      · intro w hw
        simpa using (mem_singleton.mp hw ▸ first_good)
      · norm_num [horizon]
    · have hm' : 1 ≤ m := by omega
      obtain ⟨F,hF,hcard⟩ := ih hm'
      let G := (F ×ˢ block m).image joinWords
      have hG : G.card = F.card * (block m).card := by
        dsimp [G]
        rw [card_image_iff.mpr (join_injective hF), card_product]
      have hb : 4^(m+1) ≤ (2*(m+1)+1) * (block m).card := by
        rw [block_card]
        exact Nat.four_pow_le_two_mul_add_one_mul_central_binom (m+1)
      refine ⟨G, ?_, ?_⟩
      · intro w hw
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
        have h := mem_product.mp hp
        exact append_good hm' (hF p.1 h.1) h.2
      · have hPow : (4*m+2)^m ≤ (4*(m+1)+2)^m := by
          gcongr
          omega
        have hCoef : 2*(m+1)+1 ≤ 4*(m+1)+2 := by omega
        calc
          2^(horizon (m+1)) = 2^(horizon m)*4^(m+1) := by
            rw [horizon_step, pow_add, pow_mul]
            norm_num
          _ ≤ (F.card * (4*m+2)^m)*((2*(m+1)+1)*(block m).card) := Nat.mul_le_mul hcard hb
          _ ≤ (F.card * (4*(m+1)+2)^m)*((4*(m+1)+2)*(block m).card) := by gcongr
          _ = G.card * (4*(m+1)+2)^(m+1) := by rw [hG,pow_succ]; ring

def fairPaths : Prop := ∀ m : ℕ, 1 ≤ m → ∃ F : Finset (Finset ℕ),
  (∀ w ∈ F, (∀ i ∈ w, i < m*(m+1)) ∧
    ∀ u : ℕ, 1 ≤ u → u ≤ m*(m+1) →
      0 < ((range u).filter (fun i => i ∈ w)).card ∧
      |(((range u).filter (fun i => i ∈ w)).card : ℝ) - (u:ℝ)/2| ≤ Real.sqrt (u:ℝ)) ∧
  (2:ℝ)^(m*(m+1)) / ((4:ℝ)*m+2)^m ≤ F.card

theorem checkedFairPaths : fairPaths := by
  intro m hm
  obtain ⟨F,hF,hcard⟩ := strong_count m hm
  refine ⟨F, ?_, ?_⟩
  · intro w hw
    have hg := hF w hw
    refine ⟨hg.1, ?_⟩
    intro u hu hT
    refine ⟨?_, ?_⟩
    · apply card_pos.mpr
      exact ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), hg.2.1⟩⟩
    · rw [← heads_eq_range]
      exact hg.2.2.2 u hu hT
  · apply (div_le_iff₀ (by positivity : 0 < ((4:ℝ)*m+2)^m)).mpr
    exact_mod_cast hcard

end FrontierRL.LUCB.Count

namespace FrontierRL.LUCB316.Tail

open Filter Real

noncomputable section

def duration (m : ℕ) : ℕ := m * (m + 1)

def cost (m : ℕ) : ℝ := 4 * (4 * (m : ℝ) + 2)^2

def envelope (C b : ℝ) (T : ℕ) : ℝ :=
  exp (-((T : ℝ) / (C * (1 + log (T : ℝ)) ^ b)))

private theorem slow (r K : ℝ) :
    ∀ᶠ m : ℕ in atTop, K * (log (m : ℝ)) ^ r < (m : ℝ) := by
  have hl := ((isLittleO_log_rpow_rpow_atTop r (show (0:ℝ) < 1 by norm_num)).const_mul_left K).bound
    (show (0:ℝ) < 1/2 by norm_num)
  have ht : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hl, eventually_gt_atTop 0] with m he hm
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_pos hp] at he
  exact lt_of_le_of_lt (le_trans (le_abs_self _) he) (by linarith)

private theorem estimates (m : ℕ) (hm : (144:ℝ) ≤ m) :
    log (duration m : ℝ) ≤ 3 * log (m : ℝ) ∧
    log (cost m) ≤ 3 * log (m : ℝ) ∧
    log (15 * (duration m : ℝ)^4 / 2) ≤ 13 * log (m : ℝ) := by
  have hx : (0:ℝ) < m := by linarith
  have ht : (duration m : ℝ) = (m : ℝ) * (m + 1 : ℝ) := by
    simp only [duration, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have htpos : (0:ℝ) < duration m := by rw [ht]; positivity
  have htime : log (duration m : ℝ) ≤ 3 * log (m : ℝ) := by
    have hle : (duration m : ℝ) ≤ (m : ℝ)^3 := by
      rw [ht, pow_succ', sq]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hx.le
    have h := Real.log_le_log htpos hle
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  refine ⟨htime, ?_, ?_⟩
  · have hle : cost m ≤ (m : ℝ)^3 := by
      unfold cost
      calc
        _ ≤ 4 * (6 * (m : ℝ))^2 := by gcongr; linarith
        _ = 144 * (m : ℝ)^2 := by ring
        _ ≤ (m : ℝ) * (m : ℝ)^2 := mul_le_mul_of_nonneg_right hm (by positivity)
        _ = _ := by ring
    have h := Real.log_le_log (by unfold cost; positivity) hle
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  · have hle : 15 * (duration m : ℝ)^4 / 2 ≤ (m : ℝ) * (duration m : ℝ)^4 := by
      rw [mul_div_right_comm]
      gcongr
      norm_num
      linarith
    have h := Real.log_le_log (by positivity) hle
    rw [Real.log_mul hx.ne' (by positivity), Real.log_pow] at h
    norm_num at h
    linarith

theorem checkedSeparation (C b : ℝ) (hC : 0 < C) (hb : 0 ≤ b) :
    ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧
      2 * log (15 * (duration m : ℝ)^4 / 2) + 1 < (m : ℝ) ∧
      envelope C b (duration m) < ((cost m)^m)⁻¹ := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, ht.eventually_ge_atTop 144,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1, slow 1 27,
    slow (b+1) (3 * C * (4:ℝ)^b)] with m hm hx hl hs hr
  change 1 ≤ log (m : ℝ) at hl
  rw [Real.rpow_one] at hs
  obtain ⟨htime, hcost, harg⟩ := estimates m hx
  refine ⟨hm, by linarith, ?_⟩
  have hp : (0:ℝ) < m := by linarith
  have ht' : (duration m : ℝ) = (m : ℝ) * (m + 1 : ℝ) := by
    simp only [duration, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : 1 ≤ (duration m : ℝ) := by rw [ht']; nlinarith
  have hlT := Real.log_nonneg hn
  have hlog : 0 < log (m : ℝ) := by linarith
  have hbase : 0 < cost m := by unfold cost; positivity
  have hden : 0 < C * (1 + log (duration m : ℝ)) ^ b := by positivity
  unfold envelope
  apply (Real.log_lt_log_iff (Real.exp_pos _) (by positivity)).mp
  rw [Real.log_exp, Real.log_inv, Real.log_pow, neg_lt_neg_iff]
  apply (lt_div_iff₀ hden).mpr
  calc
    _ ≤ (m : ℝ) * (3 * log (m : ℝ)) * (C * (4 * log (m : ℝ))^b) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hcost hp.le) _ hden.le (by positivity)
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact Real.rpow_le_rpow (by linarith) (by linarith) hb
    _ = (m : ℝ) * (3 * C * (4:ℝ)^b * log (m : ℝ) ^ (b+1)) := by
      rw [Real.rpow_add hlog, Real.rpow_one, Real.mul_rpow (by norm_num) hlog.le]
      ring
    _ < (m : ℝ) * m := mul_lt_mul_of_pos_left hr hp
    _ ≤ (duration m : ℝ) := by rw [ht']; nlinarith

end

end FrontierRL.LUCB316.Tail

namespace FrontierRL.LUCB316.Tail

open Finset Path

noncomputable section

-- Each word is the set of locations of ones in a string of fair bits.
-- The two independent words for arm zero are combined with Boolean OR.
abbrev Word := Finset ℕ
abbrev Outcome := (Word × Word) × (Word × Word)

def draws (T : ℕ) : Finset Outcome :=
  let fair := (range T).powerset
  (fair ×ˢ fair) ×ˢ (fair ×ˢ fair)

def streams (x : Outcome) (i : Fin 3) (u : ℕ) : Bool :=
  if i = 0 then decide (u ∈ x.1.1 ∨ u ∈ x.1.2)
  else if i = 1 then decide (u ∈ x.2.1) else decide (u ∈ x.2.2)

-- Normalized counting probability under four independent uniform bit strings.
-- A rule supplies a virtual trace for each realized triple of streams.
abbrev Rule := (s : Fin 3 → ℕ → Bool) → Trace s

def survival (rule : Rule) (T : ℕ) : Finset Outcome := by
  classical
  exact (draws T).filter (fun x => (T : WithTop ℕ) ≤ stopRound (rule (streams x)))

def tailProbability (rule : Rule) (T : ℕ) : ℝ :=
  ((survival rule T).card : ℝ) / ((draws T).card : ℝ)

private theorem draw_size (T : ℕ) :
    ((draws T).card : ℝ) = ((2:ℝ)^T * 2^T) * (2^T * 2^T) := by
  simp only [draws, card_product, card_powerset, card_range,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

private theorem keep (rule : Rule) {m T : ℕ} (hm : 2 ≤ m)
    (hl : 2 * logFactor T + 1 < (m : ℝ))
    (F : Finset Word)
    (hF : ∀ w ∈ F, (∀ i ∈ w, i < T) ∧ fairPrefix (fun j => decide (j ∈ w)) T) :
    let S := (Ico m T).powerset
    (S ×ˢ S) ×ˢ (F ×ˢ F) ⊆ survival rule T := by
  classical
  intro S x hx
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ : (x.1.1 ∈ S ∧ x.1.2 ∈ S) ∧ x.2.1 ∈ F ∧ x.2.2 ∈ F := by
    simpa only [mem_product] using hx
  have sub : ∀ w ∈ S, w ∈ (range T).powerset := by
    intro w hw
    apply mem_powerset.mpr
    intro j hj
    exact mem_range.mpr (mem_Ico.mp (mem_powerset.mp hw hj)).2
  have h₃' := hF _ h₃
  have h₄' := hF _ h₄
  unfold survival
  apply mem_filter.mpr
  constructor
  · exact mem_product.mpr ⟨mem_product.mpr ⟨sub _ h₁, sub _ h₂⟩,
      mem_product.mpr ⟨mem_powerset.mpr (fun j hj => mem_range.mpr (h₃'.1 j hj)),
        mem_powerset.mpr (fun j hj => mem_range.mpr (h₄'.1 j hj))⟩⟩
  · apply le_of_lt
    apply checkedStopBeyond (rule (streams x)) hm hl
    · intro u hu
      have h₁' : u ∉ x.1.1 := fun h => hu.not_ge (mem_Ico.mp (mem_powerset.mp h₁ h)).1
      have h₂' : u ∉ x.1.2 := fun h => hu.not_ge (mem_Ico.mp (mem_powerset.mp h₂ h)).1
      simp [streams, h₁', h₂']
    · intro i hi
      by_cases h : i = 1
      · have he : streams x i = fun j => decide (j ∈ x.2.1) := by funext j; simp [streams, h]
        rw [he]
        exact h₃'.2
      · have he : streams x i = fun j => decide (j ∈ x.2.2) := by funext j; simp [streams, hi, h]
        rw [he]
        exact h₄'.2

private theorem ratio (m T : ℕ) (hm : m ≤ T) :
    ((2:ℝ)^(T-m) * 2^(T-m) * ((2^T / (4 * m + 2)^m) * (2^T / (4 * m + 2)^m))) /
        (2^T * 2^T * (2^T * 2^T)) = (cost m ^ m)⁻¹ := by
  have ht : (2:ℝ)^(T-m) = 2^T / 2^m := by
    rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hm]
  have hf : (4:ℝ)^m = 2^m * 2^m := by rw [← mul_pow]; norm_num
  unfold cost
  rw [ht, mul_pow, hf, ← pow_mul, mul_comm 2 m, pow_mul]
  field_simp

theorem checkedFiniteTail (rule : Rule) (m : ℕ) (hm : 2 ≤ m)
    (hl : 2 * logFactor (duration m) + 1 < (m : ℝ)) :
    (cost m ^ m)⁻¹ ≤ tailProbability rule (duration m) := by
  have hmT : m ≤ duration m := by unfold duration; nlinarith
  obtain ⟨F,hF,hcard⟩ := FrontierRL.LUCB.Count.checkedFairPaths m (by omega)
  have hgood : ∀ w ∈ F, (∀ i ∈ w, i < duration m) ∧
      fairPrefix (fun j => decide (j ∈ w)) (duration m) := by
    intro w hw
    refine ⟨(hF w hw).1, ?_⟩
    intro u hu ht
    simpa only [heads, decide_eq_true_eq] using (hF w hw).2 u hu ht
  have hsub := card_le_card (keep rule hm hl F hgood)
  simp only [card_product, card_powerset, Nat.card_Ico] at hsub
  have hc : (2:ℝ)^(duration m - m) * 2^(duration m - m) * (F.card * (F.card : ℝ)) ≤
      (survival rule (duration m)).card := by exact_mod_cast hsub
  unfold tailProbability
  rw [draw_size, ← ratio m (duration m) hmT]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ hc
  have hcard' : (2:ℝ)^(duration m) / (4 * m + 2)^m ≤ F.card := hcard
  gcongr

def exponentialTail (rule : Rule) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ ∃ C : ℝ, 0 < C ∧ ∃ t₀ : ℕ,
    ∀ t : ℕ, t₀ ≤ t → tailProbability rule t ≤ envelope C b t

theorem checkedNoExponentialTail (rule : Rule) : ¬ exponentialTail rule := by
  rintro ⟨b, hb, C, hC, t₀, h⟩
  obtain ⟨m, ⟨hm, hl, hsep⟩, h₀⟩ :=
    ((checkedSeparation C b hC hb).and (Filter.eventually_ge_atTop t₀)).exists
  have hmt : m ≤ duration m := by unfold duration; nlinarith
  exact hsep.not_ge ((checkedFiniteTail rule m hm hl).trans (h _ (h₀.trans hmt)))

theorem checkedLeastLabelCounterexample : ¬ exponentialTail makeTrace :=
  checkedNoExponentialTail makeTrace

end

end FrontierRL.LUCB316.Tail
namespace FrontierRL.LUCB316.Path

-- Agreement of the observations available in every arm's first `T` draws.
def agreePrefix (streams streams' : Fin 3 → ℕ → Bool) (T : ℕ) : Prop :=
  ∀ i j, j < T → streams i j = streams' i j

private theorem headsAgreement {streams streams' : Fin 3 → ℕ → Bool} {T u : ℕ}
    (h : agreePrefix streams streams' T) (i : Fin 3) (hu : u ≤ T) :
    heads (streams i) u = heads (streams' i) u := by
  unfold heads
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, hb⟩
    exact ⟨hj, (h i j (lt_of_lt_of_le hj hu)).symm.trans hb⟩
  · rintro ⟨hj, hb⟩
    exact ⟨hj, (h i j (lt_of_lt_of_le hj hu)).trans hb⟩

private theorem empiricalAgreement {streams streams' : Fin 3 → ℕ → Bool} {T : ℕ}
    (h : agreePrefix streams streams' T) (c : Fin 3 → ℕ) (hc : ∀ i, c i ≤ T) :
    empirical streams c = empirical streams' c := by
  funext i
  unfold empirical
  rw [headsAgreement h i (hc i)]

private theorem selectionAgreement {streams streams' : Fin 3 → ℕ → Bool} {T : ℕ}
    (h : agreePrefix streams streams' T) (c : Fin 3 → ℕ) (hc : ∀ i, c i ≤ T)
    (r : ℕ) :
    chooseLeader streams c = chooseLeader streams' c ∧
      chooseChallenger streams c r = chooseChallenger streams' c r := by
  have he := empiricalAgreement h c hc
  have hu : upper streams c r = upper streams' c r := by
    funext i
    unfold upper
    rw [he]
  have hl : chooseLeader streams c = chooseLeader streams' c := by
    unfold chooseLeader
    rw [he]
  refine ⟨hl, ?_⟩
  simp only [chooseChallenger, hl, hu]

private theorem virtualCountsBound (streams : Fin 3 → ℕ → Bool) (k : ℕ) :
    ∀ i, virtualCounts streams k i ≤ k + 1 := by
  induction k with
  | zero =>
    intro i
    simp [virtualCounts]
  | succ k ih =>
    intro i
    rw [virtualCounts]
    dsimp only
    have hi := ih i
    split <;> omega

private theorem virtualCountsAgreement {streams streams' : Fin 3 → ℕ → Bool} {T : ℕ}
    (h : agreePrefix streams streams' T) (k : ℕ) (hk : k + 1 ≤ T) :
    virtualCounts streams k = virtualCounts streams' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev : k + 1 ≤ T := by omega
    have hcounts := ih hprev
    have hsel := selectionAgreement h (virtualCounts streams k)
      (fun i => (virtualCountsBound streams k i).trans hprev) (k + 4)
    funext i
    simp only [virtualCounts]
    rw [← hcounts, hsel.1, hsel.2]

-- Each virtual round through `T` uses only the supplied prefixes.
theorem checkedRoundAgreement {streams streams' : Fin 3 → ℕ → Bool} {T r : ℕ}
    (h : agreePrefix streams streams' T) (hr : 4 ≤ r) (hrT : r ≤ T) :
    (makeTrace streams).counts r = (makeTrace streams').counts r ∧
    (makeTrace streams).h r = (makeTrace streams').h r ∧
    (makeTrace streams).l r = (makeTrace streams').l r ∧
    (stopped (makeTrace streams) r ↔ stopped (makeTrace streams') r) := by
  let k := r - 4
  have hk : k + 1 ≤ T := by dsimp [k]; omega
  have hc := virtualCountsAgreement h k hk
  have hbound : ∀ i, virtualCounts streams k i ≤ T :=
    fun i => (virtualCountsBound streams k i).trans hk
  have hs := selectionAgreement h (virtualCounts streams k) hbound r
  have he := empiricalAgreement h (virtualCounts streams k) hbound
  change virtualCounts streams k = virtualCounts streams' k ∧
    chooseLeader streams (virtualCounts streams k) =
      chooseLeader streams' (virtualCounts streams' k) ∧
    chooseChallenger streams (virtualCounts streams k) r =
      chooseChallenger streams' (virtualCounts streams' k) r ∧ _
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [← hc, hs.1]
  · rw [← hc, hs.2]
  · unfold stopped
    change (upper streams (virtualCounts streams k) r (chooseChallenger streams (virtualCounts streams k) r) <
      lower streams (virtualCounts streams k) r (chooseLeader streams (virtualCounts streams k))) ↔
      (upper streams' (virtualCounts streams' k) r (chooseChallenger streams' (virtualCounts streams' k) r) <
      lower streams' (virtualCounts streams' k) r (chooseLeader streams' (virtualCounts streams' k)))
    rw [← hc, hs.1, hs.2]
    simp only [lower, upper, he]

private theorem stopRoundLeIff {streams : Fin 3 → ℕ → Bool} (trace : Trace streams) (T : ℕ) :
    ((T : WithTop ℕ) ≤ stopRound trace) ↔ ∀ r, 4 ≤ r → r < T → ¬stopped trace r := by
  classical
  unfold stopRound
  split
  · rename_i hex
    constructor
    · intro ht r hr hrT hstop
      have htNat : T ≤ Nat.find hex := WithTop.coe_le_coe.mp ht
      have hfind := Nat.find_min' hex ⟨hr, hstop⟩
      omega
    · intro hstop
      have htNat : T ≤ Nat.find hex := by
        by_contra hn
        exact hstop (Nat.find hex) (Nat.find_spec hex).1 (by omega) (Nat.find_spec hex).2
      exact WithTop.coe_le_coe.mpr htNat
  · rename_i hex
    constructor
    · intro _ r hr _ hstop
      exact hex ⟨r, hr, hstop⟩
    · intro _
      exact le_top

private theorem stopRoundLtIff {streams : Fin 3 → ℕ → Bool} (trace : Trace streams) (T : ℕ) :
    ((T : WithTop ℕ) < stopRound trace) ↔ ∀ r, 4 ≤ r → r ≤ T → ¬stopped trace r := by
  classical
  unfold stopRound
  split
  · rename_i hex
    constructor
    · intro ht r hr hrT hstop
      have htNat : T < Nat.find hex := WithTop.coe_lt_coe.mp ht
      have hfind := Nat.find_min' hex ⟨hr, hstop⟩
      omega
    · intro hstop
      have htNat : T < Nat.find hex := by
        by_contra hn
        exact hstop (Nat.find hex) (Nat.find_spec hex).1 (by omega) (Nat.find_spec hex).2
      exact WithTop.coe_lt_coe.mpr htNat
  · rename_i hex
    constructor
    · intro _ r hr _ hstop
      exact hex ⟨r, hr, hstop⟩
    · intro _
      exact WithTop.coe_lt_top T

-- The actual smallest-label trace's non-strict tail event is determined by the prefixes.
theorem checkedPrefixAgreement {streams streams' : Fin 3 → ℕ → Bool} {T : ℕ}
    (h : agreePrefix streams streams' T) :
    (T : WithTop ℕ) ≤ stopRound (makeTrace streams) ↔
      (T : WithTop ℕ) ≤ stopRound (makeTrace streams') := by
  rw [stopRoundLeIff, stopRoundLeIff]
  constructor
  · intro ht r hr hrT
    exact fun hs => ht r hr hrT ((checkedRoundAgreement h hr hrT.le).2.2.2.mpr hs)
  · intro ht r hr hrT
    exact fun hs => ht r hr hrT ((checkedRoundAgreement h hr hrT.le).2.2.2.mp hs)

-- The actual smallest-label trace's strict tail event is also prefix determined.
theorem checkedStrictPrefixAgreement {streams streams' : Fin 3 → ℕ → Bool} {T : ℕ}
    (h : agreePrefix streams streams' T) :
    (T : WithTop ℕ) < stopRound (makeTrace streams) ↔
      (T : WithTop ℕ) < stopRound (makeTrace streams') := by
  rw [stopRoundLtIff, stopRoundLtIff]
  constructor
  · intro ht r hr hrT
    exact fun hs => ht r hr hrT ((checkedRoundAgreement h hr hrT).2.2.2.mpr hs)
  · intro ht r hr hrT
    exact fun hs => ht r hr hrT ((checkedRoundAgreement h hr hrT).2.2.2.mp hs)

end FrontierRL.LUCB316.Path
namespace FrontierRL.LUCB316.Certificate

open Path Tail Filter

def balancedWords : Prop := FrontierRL.LUCB.Count.fairPaths

theorem checkedBalancedWords : balancedWords :=
  FrontierRL.LUCB.Count.checkedFairPaths

def pathObstruction : Prop :=
  ∀ (s : Fin 3 → ℕ → Bool) (trace : Trace s) (m T : ℕ), 2 ≤ m →
    2 * logFactor T + 1 < (m : ℝ) → zeroPrefix (s 0) m →
    (∀ i : Fin 3, i ≠ 0 → fairPrefix (s i) T) → (T : WithTop ℕ) < stopRound trace

theorem checkedPathObstruction : pathObstruction := by
  intro s trace m T
  exact checkedStopBeyond trace

def causalTail : Prop :=
  ∀ (s s' : Fin 3 → ℕ → Bool) (T : ℕ), agreePrefix s s' T →
    ((T : WithTop ℕ) ≤ stopRound (makeTrace s) ↔ (T : WithTop ℕ) ≤ stopRound (makeTrace s'))

theorem checkedCausalTail : causalTail := by
  intro s s' T
  exact checkedPrefixAgreement

def finiteLower : Prop :=
  ∀ (rule : Rule) (m : ℕ), 2 ≤ m → 2 * logFactor (duration m) + 1 < (m : ℝ) →
    (cost m ^ m)⁻¹ ≤ tailProbability rule (duration m)

theorem checkedFiniteLower : finiteLower :=
  checkedFiniteTail

def defeatEnvelope : Prop :=
  ∀ C b : ℝ, 0 < C → 0 ≤ b → ∀ᶠ m : ℕ in atTop,
    2 ≤ m ∧ 2 * logFactor (duration m) + 1 < (m : ℝ) ∧
      envelope C b (duration m) < ((cost m)^m)⁻¹

theorem checkedDefeatEnvelope : defeatEnvelope := by
  intro C b
  exact checkedSeparation C b

def allChoices : Prop := ∀ rule : Rule, ¬ exponentialTail rule

theorem checkedAllChoices : allChoices :=
  checkedNoExponentialTail

def counterexample : Prop :=
  ¬ ∃ b : ℝ, 0 ≤ b ∧ ∃ C : ℝ, 0 < C ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    tailProbability makeTrace t ≤ Real.exp (-((t : ℝ) / (C * (1 + Real.log (t : ℝ)) ^ b)))

theorem checkedCounterexample : counterexample :=
  checkedLeastLabelCounterexample

end FrontierRL.LUCB316.Certificate

-- Public target comparisons and axiom reports.
example : FrontierRL.LUCB316.Certificate.balancedWords := FrontierRL.LUCB316.Certificate.checkedBalancedWords
#print axioms FrontierRL.LUCB316.Certificate.checkedBalancedWords
example : FrontierRL.LUCB316.Certificate.pathObstruction := FrontierRL.LUCB316.Certificate.checkedPathObstruction
#print axioms FrontierRL.LUCB316.Certificate.checkedPathObstruction
example : FrontierRL.LUCB316.Certificate.causalTail := FrontierRL.LUCB316.Certificate.checkedCausalTail
#print axioms FrontierRL.LUCB316.Certificate.checkedCausalTail
example : FrontierRL.LUCB316.Certificate.finiteLower := FrontierRL.LUCB316.Certificate.checkedFiniteLower
#print axioms FrontierRL.LUCB316.Certificate.checkedFiniteLower
example : FrontierRL.LUCB316.Certificate.defeatEnvelope := FrontierRL.LUCB316.Certificate.checkedDefeatEnvelope
#print axioms FrontierRL.LUCB316.Certificate.checkedDefeatEnvelope
example : FrontierRL.LUCB316.Certificate.allChoices := FrontierRL.LUCB316.Certificate.checkedAllChoices
#print axioms FrontierRL.LUCB316.Certificate.checkedAllChoices
example : FrontierRL.LUCB316.Certificate.counterexample := FrontierRL.LUCB316.Certificate.checkedCounterexample
#print axioms FrontierRL.LUCB316.Certificate.checkedCounterexample

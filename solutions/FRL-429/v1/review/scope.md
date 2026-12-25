# Formal-to-Informal Correspondence and Scope Audit · FRL-429

This document records the exact formalization scope and clause-by-clause audit of `Solution.lean` (`2,271` lines, `236,505` bytes, SHA-256 `1af7938ac0a92ad247c4760bc4e582e9435718f9f88c2bc0c13ae8a6f25a30e0`) against the frozen specification `questions/FRL-429/v1/question.json` (SHA-256 `30372fe9bc27737a8cd6856ae6a87aa94cfdff4582bb62e0eb4696ac80d10ae2`).

*Human technical review is pending; no priority claim is made.*

---

## Independent Replay and Hygiene Verdict

**PASS (byte-for-byte replay parity with `verification.json`; hygiene and boundary checks clean; within default asset size limit).**

- **Replay API:** Independent invocation of `publication.certificates.compile_file` and `publication.certificates.document` on `Solution.lean` and `targets.json`.
- **Toolchain & Libraries:** Pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and Mathlib (`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, manifest SHA-256 `d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8`), platform `macOS arm64`, binary SHA-256 `9544be237d91099efe1db8cb97d0c359fa13aa94f565e9972bfb8b63abbcb437`.
- **Command:** `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean` (elapsed `59.10 s`, `exit_code = 0`, `stderr = ""`).
- **Receipt parity:** `audit_replay.json` agrees **byte for byte** with `verification.json` across every field (`source_sha256`, `command`, `date`, `exit_code`, `stdout`, `stderr`, `checks`, `axioms`, and pinned package revisions; `diff_keys = []`).
- **Target ordering:** All `4` declarations in `targets.json` match the `4` `example` / `#print axioms` checks at lines 2264–2271 of `Solution.lean` in exact source order.
- **Axioms:** Exclusively `["propext", "Classical.choice", "Quot.sound"]` across all `4` certified targets.
- **Hygiene & asset bounds:**
  - `set_option autoImplicit false` (line 13); zero other `set_option` directives (zero `maxHeartbeats` overrides).
  - Zero `/-` / `-/` block comments.
  - Zero occurrences of disallowed tokens (`sorry`, `admit`, `unsafe`, `axiom`, `partial`, `extern`, `macro`, `run_cmd`, `elab`, `native_decide`, `implemented_by`, `csimp`); `#` appears exclusively in the `4` terminal `#print axioms` directives.
  - Zero `_stage/*.olean` leftovers.
  - `Solution.lean` is `236,505` bytes (`<= 256,000`), passing `quality.boundary.check_content` directly without any size exception.

---

## Clause-by-Clause Correspondence Against `question.json`

| Frozen clause (`question.json`) | Formal counterpart in `Solution.lean` | Audit verdict |
| --- | --- | --- |
| $K \ge 2$ arms, bandit feedback, losses in $[0, 1]$ | Arm set `Fin K` with `hK : 2 ≤ K`; `BanditPolicy K` (lines 28–32) maps `(t : ℕ)` and past observed pairs `Fin t → Fin K × ℝ` measurably to a simplex distribution (`prob_nonneg`, `prob_sum_one`); `obsHistory` (line 41) reveals only `(x s, a.loss s.1 ... (x s))`; `DetAdversary.loss_mem` (line 36) and `StochEnv.support_Icc` (line 104) enforce losses in `[0, 1]^K`. | **Exact match.** |
| Anytime policy, unaware of $T$ and the regime | `policyPi K hK : BanditPolicy K` (lines 745–750) depends only on `K` and `hK`; no horizon $T$, environment law, or regime indicator enters `policyPi`. | **Exact match.** |
| Adaptive adversary using past actions and its own randomization before the current draw | `DetAdversary K` (line 34) selects `loss t : (Fin t → Fin K) → (Fin K → ℝ)` from past actions before round-$t$ draw; `RandAdversary K Ω` (line 80) equips the adversary with private randomization `(Ω, R.μ)` independent of learner draws (`pathWeight`, `detExpect`, `randArmRegret`, lines 45–94). | **Exact match.** |
| Pseudo-regret $R(T) = \max_{i \in [K]} \mathbb{E}[\sum_{t=1}^T \ell_{t, I_t} - \sum_{t=1}^T \ell_{t, i}]$ (excluding realized hindsight-best arm per `boundary`) | `detArmRegret` (line 75), `randArmRegret` (line 94), and `advPseudoRegret` (line 98, taking `univ.sup'` over `j : Fin K`). In the stochastic regime, `stochPseudoRegret` (line 197) is `advPseudoRegret` against `stochAsRandAdv E`, proved equal to `randArmRegret` against the unique best arm in `stochPseudoRegret_eq_bestArm` (line 198). | **Exact match.** |
| Universal $C$ with $R(T) \le C\sqrt{KT}$ for all $T \ge 1$ and all adaptive adversaries | `AdversarialRobustSpec` (line 2254) and `policyPi_adversarial` (line 2260) prove `advPseudoRegret hK (policyPi K hK) R T ≤ 50 * √(K * T)` for all `2 ≤ K`, `1 ≤ T`, and all `RandAdversary K Ω`. | **Exact match.** |
| Universal $R(T) = O(\log T)$ on every fixed i.i.d. $[0, 1]^K$ instance with a unique best arm | `StochEnv K` (line 101), `HasUniqueBestArm` (line 114), `StochasticLogSpec` (line 2255), and `policyPi_stochastic_log` (line 2262) prove `∃ C, ∀ T ≥ 2, stochPseudoRegret hK (policyPi K hK) E T ≤ C * log T` for every fixed i.i.d. law `ν` on `[0, 1]^K` with unique best arm (including correlated arms and degenerate means `0` or `1`). | **Exact match.** |
| Sharp benchmark: independent $\mathrm{Bernoulli}(1/2 + \Delta_i)$ losses (one $\Delta_i = 0$, others in $(0, 1/2]$); inner $\limsup_{T\to\infty} R(T)/\log T$ first, outer $\limsup_{\|\Delta\|\to 0} \le 1/2$ uniformly over orientations | `ValidGap K Δ` (line 213), `bernoulliEnv Δ hΔ` (`Measure.pi` of `bernMeasure (1/2 + Δ i)`, line 232), `SmallGapBernoulliSpec` (line 2256), and `policyPi_small_gap_bernoulli` (line 2264). Filter `comap (fun Δ => ‖Δ.1‖) (nhdsWithin 0 (Set.Ioi 0))` is proved `NeBot` (lines 2229–2233), and both inner and outer `limsup` are proved `IsCoboundedUnder` and bounded above (zero `ConditionallyCompleteLattice` junk values). | **Exact match.** |
| Single policy family for every $K \ge 2$ satisfying all three guarantees simultaneously | `MainTheoremSpec` (line 2257) and `main_theorem` (line 2258) existentially witness `policyPi K hK` simultaneously obeying `AdversarialRobustSpec`, `StochasticLogSpec`, and `SmallGapBernoulliSpec`. | **Exact match.** |

---

## Certified Targets (`targets.json`, Exact Source Order)

| # | Lean Declaration (`FrontierRL.FRL429.*`) | Target Spec (`FrontierRL.FRL429.*`) | Mathematical Content Verified |
| --- | --- | --- | --- |
| 1 | `policyPi_adversarial` | `PolicyPiAdversarialSpec` | Theorem 1(1): For all `K ≥ 2`, `T ≥ 1`, and all randomized adaptive adversaries `R`, `advPseudoRegret hK (policyPi K hK) R T ≤ 50 * √(K * T)`. |
| 2 | `policyPi_stochastic_log` | `PolicyPiStochasticLogSpec` | Theorem 1(2): For all `K ≥ 2` and every i.i.d. `[0, 1]^K` environment `E` with a unique best arm, `∃ C, ∀ T ≥ 2, stochPseudoRegret hK (policyPi K hK) E T ≤ C * log T`. |
| 3 | `policyPi_small_gap_bernoulli` | `PolicyPiSmallGapBernoulliSpec` | Theorem 1(3): For all `K ≥ 2`, $\limsup_{\|\Delta\|\to 0} \frac{\limsup_{T\to\infty} R(T)/\log T}{\sum_{i:\Delta_i>0} 1/\Delta_i} \le \frac{1}{2}$ on independent $\mathrm{Bernoulli}(1/2 + \Delta_i)$ losses, uniformly over all gap orientations. |
| 4 | `main_theorem` | `MainTheoremSpec` | Theorem 1 (combined): For every `K ≥ 2`, there exists a single anytime policy `P : BanditPolicy K` (witnessed by `policyPi K hK`) simultaneously satisfying all three guarantees. |

---

## Honest Scope Boundaries and Formalization Notes

1. **Pseudo-regret vs. realized hindsight-best arm regret:** In exact agreement with the `boundary` clause of `question.json`, all guarantees concern the pseudo-regret $R(T) = \max_{i \in [K]} \mathbb{E}[\sum_{t=1}^T (\ell_{t, I_t} - \ell_{t, i})]$ against fixed comparator arms. The stronger expected regret against the realized hindsight-best arm $\mathbb{E}[\sum_{t=1}^T \ell_{t, I_t} - \min_i \sum_{t=1}^T \ell_{t, i}]$ under an adaptive adversary is known to be incompatible with simultaneous $O(\log T)$ stochastic regret (Auer & Chiang 2016) and is not claimed.
2. **Upper bound route (Lai–Robbins converse not re-formalized):** Consistent with `question.json` ("This selects the stochastic-upper-bound route of the source's question"), `Solution.lean` certifies the sharp upper bound $\le 1/2$ matching the classical Lai–Robbins converse $1/2$. Re-proving the Lai–Robbins lower bound or studying self-bounding lower bounds in intermediate regimes is outside the scope of `Solution.lean`.
3. **Universe level of adversary randomness `Ω`:** Because a Lean `def ... : Prop` cannot quantify over an unbound universe level without an explicit universe parameter, `AdversarialRobustSpec` quantifies over `Ω : Type` (universe `Type 0`, covering all standard probability spaces such as $\mathbb{R}$, $\mathbb{N} \to \mathbb{R}$, and Polish/Borel spaces). The underlying theorem `theorem1_adversarial_any` (line 1147) proves the exact same bound universe-polymorphically for arbitrary `{Ω : Type*}`.
4. **Norm on $\Delta \in \mathbb{R}^K$:** In `SmallGapBernoulliSpec`, `‖Δ.1‖` is Mathlib's `Pi` ($\ell_\infty$) norm on `Fin K → ℝ`. Because `K` is fixed in the quantifier, all norms on $\mathbb{R}^K$ are equivalent and induce the identical filter `comap (fun Δ => ‖Δ.1‖) (nhdsWithin 0 (Set.Ioi 0))`. In fact, `theorem1_small_gap_quantitative` (line 2178) establishes the quantitative small-gap bound $\limsup_{T\to\infty} R(T)/\log T \le \frac{1/4 + 2^{1-1/(4\delta)}}{1/2 - 2\delta}\sum_{i\ne i^*} 1/\Delta_i$ for *every* i.i.d. `[0, 1]^K` environment `StochEnv K` with unique best arm and $\max_{i \ne i^*} \Delta_i \le \delta \le 1/20$, not only Bernoulli laws.
5. **Proof strengthenings in `Solution.lean`:** Compared with an expectation-level Jensen proof of Lemma 7 and a tape-coupling proof of Lemma 9(1), `Solution.lean` proves Lemma 7 **pathwise** (`lemma7_penTs_pathwise`, line 1185) and proves Lemma 9(1) directly via a stopped exponential supermartingale (`expSupermart_le_one`, line 1525, using Mathlib's `hasSubgaussianMGF_of_mem_Icc`) and `sum_inv_sq_lt_two` ($\sum_{n=1}^T 1/n^2 < 2$).
6. **Explicit but unoptimized universal adversarial constant:** `Solution.lean` certifies the explicit universal constant $C = 50$ (the proof budget totals $< 36.5$). Consistent with `question.json` ("without fixing its numerical constant"), no attempt was made to minimize $C$ or optimize the initial activation epoch $T_{m^*(K)-1} \ge 2^{32}$ for finite-horizon empirical benchmarks.
7. **External review status:** Human technical review is pending; no priority claim is made.

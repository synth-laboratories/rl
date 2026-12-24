# Formal-to-Informal Correspondence Audit · FRL-559

This review audits `Solution.lean` (`2,065` lines, `106,012` bytes, SHA-256 `b50e7c39ef38a7874fa00abd0797f8371e2334f03ca8f5ae4fc5887386a23fe9`) line-by-line against the frozen specification in `questions/FRL-559/v1/question.json` (SHA-256 `7534991d168c08f929aa549b4ec1c3422dae9062f7c5e6ec8404d309f380e6e9`).

## Independent Replay and Hygiene Verdict

**PASS (exact match, zero diff).**

- **Replay command:** Read-only in-memory call to `publication.certificates.compile_file` invoking pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`) with flags `--trust=0 -M3600 -j2 -DwarningAsError=true`.
- **Exit status:** `exit_code = 0`, empty `stderr`, zero warnings.
- **Receipt parity:** Exact diff `{}` against saved `verification.json` on all fields (`source_sha256`, `binary_sha256_on_review_host`, `mathlib_manifest_sha256`, `package_revisions`, `checks`, `axioms`, `stdout`, `stderr`, `exit_code`).
- **Target ordering:** All 7 certified targets in `targets.json` match the 7 `example` / `#print axioms` declarations at lines 2052–2065 of `Solution.lean` in exact order.
- **Axioms:** Strictly `["propext", "Classical.choice", "Quot.sound"]` across all 7 certified targets.
- **Hygiene & asset bounds:**
  - `set_option autoImplicit false` (line 10); only standard Mathlib imports (lines 1–8).
  - Token scan on proof body (pre-suffix, comments stripped): zero occurrences of `sorry`, `admit`, `unsafe`, `axiom`, `axioms`, `partial`, `extern`, `run_cmd`, `macro`, `elab`, `native_decide`, `implemented_by`, `#`, or block comments `/-`.
  - Asset size `106,012` bytes `< 256,000` bytes (`250 KiB` limit), and `quality.boundary.check_content` passes with zero banned matches.

---

## Line-by-Line Correspondence Against `question.json`

| Frozen clause (`question.json`) | Formal counterpart in `Solution.lean` | Audit verdict |
| --- | --- | --- |
| Oblivious adversary fixes $\ell_t \in [0, 1]^K$ and nonnegative integer delays $d_t$ | `ℓ : ℕ → Fin K → ℝ`, `ValidLoss ℓ` (`∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1`, lines 25–26), `d : ℕ → ℕ`. | **Exact match.** 0-indexed round `t : ℕ` corresponds to 1-indexed round $t + 1$; release and occupancy inequalities are shift-invariant. |
| Empty initial tracking set; at round $t$ learner chooses arm and admission using only past history (no $T$, $D$, $d_{\max}$, or peak bound) | `runDet step ℓ d 0 = []` (line 36); `DetPolicy K := History K → Fin K × Bool` (line 23); `detArm`, `detAdmit` query `step (runDet step ℓ d t)` (lines 47–51). | **Exact match.** |
| Admitted index $s$ stays until end of round $s + d_s$, when $(s, \ell_s(I_s))$ is revealed and slot is freed; untracked rounds emit no signal | `detFeedback` filters `List.range (t + 1)` strictly on `detAdmit ... u = true ∧ u + d u = t`, emitting `some (u, ℓ u (detArm ... u))` (lines 53–57); `runDet_spec` (lines 65–103) proves equivalence with `runDet`. | **Exact match.** Note: `Feedback := List (ℕ × ℝ)` orders simultaneous releases canonically by increasing `u`; any policy consuming unordered sets factors identically through this canonical list representation. |
| New admissions precede all same-round releases; hard pathwise cap $C$ on every run | `occupiedSet` counts `u < t` with `detAdmit ... u = true ∧ t ≤ u + d u` (line 111), so rounds released at end of round `t` (`u + d u = t`) still occupy slots during round `t`'s admission. `DetLearner.cap_respect` (lines 118–120) enforces `C ≤ occupiedAt step ℓ d t → detAdmit step ℓ d t = false` on every valid run; `detLearner_occupied_le` (lines 146–164) proves both `occupiedAt t ≤ C` and `occupiedAt t + 1[admit t] ≤ C` for all `t`. | **Exact match (strictly stronger for disproof).** Because `cap_respect` is restricted to actual valid protocol runs (not synthetic unreachable histories), the universally quantified disproof covers a strictly wider class of learners. Moreover, `silent_admit_card_le_cap` (lines 237–254) only invokes `cap_respect` on `(fun _ _ => 0, fun _ => T_M)`, which itself satisfies all regret-evaluation conditions on $[0, T_M)$. |
| Expected regret $R_T = \mathbb{E}[\sum_{t=1}^T \ell_t(I_t)] - \min_a \sum_{t=1}^T \ell_t(a)$ over all learner randomization including admission | Formalized in **two** independent models: (1) `RandLearner K C Ω` (lines 509–524): arbitrary universe-polymorphic measurable space `(Ω, [MeasurableSpace Ω])`, probability measure `μ`, pathwise-valid family `det : Ω → DetLearner K C`, minimal `arm_measurable` assumption; `randRegret` (line 522) proved equal to `∫ ω, detRegret ... ∂L.μ` (`randRegret_eq_integral`, lines 546–551). (2) `BehavLearner K C` (lines 697–714): arbitrary causal Markov kernel `stepProb : History K → Fin K × Bool → ℝ` (covering arm-dependent admission) with `cap_respect` restricted to positive-probability reachable prefixes (`0 < trajProb ... t τ → C ≤ trajOccupied d τ → ∀ a, stepProb ... (a, true) = 0`), exact finite trajectory law `trajProb`, and expected regret `behavRegret`. | **Exact match.** `RandLearner` covers arbitrary persistent internal randomness / hidden state and continuous seeds; `BehavLearner` covers all observable-history-dependent Markov-kernel learners with zero measurability axioms. |
| Prefix evaluation conditions: $T \ge 3$, $0 \le d_t \le T$, $D = \sum_{t=1}^T d_t$ (all trials, including untracked and post-horizon), $C \le (D + T)/\sqrt{TK}$ | Every witness `(T, ℓ, d)` in `mainDisproof` and `behavioralDisproof` satisfies `3 ≤ T`, `ValidLoss ℓ`, `∀ t < T, d t ≤ T`, `totalDelay d T = ∑ t ∈ Finset.range T, d t`, and `(C : ℝ) ≤ ((totalDelay d T : ℝ) + (T : ℝ)) / Real.sqrt ((T : ℝ) * (K : ℝ))` (lines 1986–2047). Second conjunct of both theorems additionally proves `∀ t < T, t + d t < T` (zero post-horizon arrivals). | **Exact match.** |
| Negation of $R_T \le \widetilde O\!\left((T(D+T)K/C)^{1/3} + \sqrt{(D+T)\log K}\right)$ with universal constants and fixed polylog in $T, K$ | `targetBound T D K C` (lines 1162–1164) matches $B(T, D, K, C)$ verbatim with natural logarithm `Real.log`. Both `mainDisproof` and `behavioralDisproof` prove `∀ K ≥ 2, ∀ C ≥ 1, ∀ learner, ∀ A > 0, ∀ p ≥ 0, ∃ valid (T, ℓ, d), A * (1 + Real.log (T * K)) ^ p * targetBound T (totalDelay d T) K C < regret`. | **Exact match (strictly stronger).** Quantifying `(K, C)` outside `(learner, A, p)` refutes even $(K, C)$-dependent constants and exponents. Changing logarithm base, splitting $(\log T)^a (\log K)^b$, adding a separate polylog term (since $B \ge \sqrt{3 \ln 2} > 1$), or including $\log(DC)$ (since $D \le T^2$) are all absorbed into `(A, p)`. |

---

## Certified Targets (`targets.json`, exact order)

| # | Declaration (`FrontierRL.DelayCapacity559.Certificate`) | Mathematical content verified |
| --- | --- | --- |
| 1 | `checkedProtocolAndValidInstances` (`protocolAndValidInstances`) | Pathwise hard-capacity invariant for `DetLearner`, probability normalization for `BehavLearner`, Bochner-integral regret identity for `RandLearner`, and full instance validity for geometric schedules under both `blockDelay` and `strictBlockDelay`. |
| 2 | `checkedZeroFeedbackCoupling` (`zeroFeedbackCoupling`) | Silent execution equivalence on all-long delays (`silent_eq_allLongDelay`), silent admission budget $\le C$ (`silent_admit_card_le_cap`), pigeonhole lower bound $M \le |\text{quiet}| + C$ (`quietBlocks_card_ge`), and the Zero-Feedback Coupling Lemma for both delay variants. |
| 3 | `checkedPointwiseAveraging` (`pointwiseAveraging`) | Pointwise deterministic normalized-regret averaging lower bound $(M - C)(K - 1) \le \sum_k (\sum_j \text{detRegret}) / T_{k+1}$ for both delay variants. |
| 4 | `checkedRandomizedLinearRegret` (`randomizedLinearRegret`) | Minimax linear-regret existence $(1 - C/M)(1 - 1/K) T_{k+1} \le R_{T_{k+1}}$ for both `RandLearner` and `BehavLearner` under both delay variants. |
| 5 | `checkedGeometricTargetBound` (`geometricTargetBound`) | Geometric target-bound upper bound $B \le (\text{baseRateConst}(K, C) / r^{1/3}) T$ and explicit $r^{1/3}$ lower bound on $R_T / B$ for `RandLearner`. |
| 6 | `checkedMainDisproof` (`mainDisproof`) | Full negation of FRL-559 for arbitrary `RandLearner K C Ω`, both primary (`d t ≤ T`) and strict no-post-horizon (`t + d t < T`) variants. |
| 7 | `checkedBehavioralDisproof` (`behavioralDisproof`) | Full negation of FRL-559 for arbitrary causal `BehavLearner K C`, both primary and strict variants. |

---

## Remaining Bridge and Honest Scope Notes

- **Formal bridge for the frozen question:** **None.** Every component of the binary question in `FRL-559/v1/question.json`—protocol dynamics, admission-before-release precedence, pathwise hard cap on actual runs, both probability-space and behavioral randomized learners, exact instance validity, total delay accounting, natural-log target bound, and strict violation against any $A (1 + \log(TK))^p$—is proved inside Lean 4 with standard axioms only.
- **Minor technical notes:**
  1. In `frl_559_disproof_*`, the hypothesis `_hp : 0 ≤ p` is unused because `Nat.le_ceil p` holds for all `p : ℝ`, so the theorem actually holds for every real `p` (strictly stronger than `0 ≤ p`).
  2. The translation from alternative $\widetilde O$ conventions (base-2 logs, additive polylog terms, or separate $(\log T)^a (\log K)^b$ factors) to $A (1 + \ln(TK))^p$ is elementary and recorded in `statement.md` and `manuscript.md`.
  3. Two supplementary prose results in `manuscript.md`—the power-tower schedule achieving $D \le T^{1+\delta}$ (Section 4, Remark 2) and the asymptotically tight uniform $C$-subset scale-probing upper bound on the $MK$-instance family (Section 5)—lie outside the Lean certificate and are not required to settle FRL-559.
  4. Independent human peer review and priority confirmation remain pending.

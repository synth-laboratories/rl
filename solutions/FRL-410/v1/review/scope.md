# Formal-to-Informal Correspondence Audit · FRL-410

This review audits `Solution.lean` (`5,215` lines, `255,522` bytes, SHA-256 `cee94bc2b06e5135aad0975f466db347ed5cae1d20e698d27ea3767c5cc5617c`) directly against the frozen specification in `questions/FRL-410/v1/question.json` (SHA-256 `c146226b8291111714f65e44d99b211c171a8feb7cd3802fa3a878301d3f01a0`).

## Independent Replay and Hygiene Verdict

**PASS (exact technical replay parity; hygiene, boundary, and default `256,000`-byte asset cap clean).**

- **Replay API:** Read-only call to `publication.certificates.compile_file` invoking pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and Mathlib (`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, manifest SHA-256 `d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8`) with flags `--trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean` (elapsed `49 s`).
- **Exit status:** `exit_code = 0`, `stderr = ""` (zero warnings).
- **Receipt parity:** Exact match with `verification.json` on every technical field (`command`, `source_sha256`, `lean`, `binary_sha256_on_review_host`, `platform`, `mathlib`, `mathlib_manifest_sha256`, `package_revisions`, `exit_code`, `stdout`, `stderr`, `checks`, `axioms`; only `date` ticked across UTC midnight between `2026-12-24` and `2026-12-25`). Full replay receipt saved in `audit_replay.json`.
- **Target ordering:** All 9 declarations in `targets.json` match the 9 `example` / `#print axioms` checks at lines 5198–5215 of `Solution.lean` in exact source order.
- **Axioms:** Exclusively `["propext", "Classical.choice", "Quot.sound"]` across all 9 certified targets.
- **Hygiene & asset bounds:**
  - `set_option autoImplicit false` (line 13); zero other `set_option` directives (zero `maxHeartbeats` overrides).
  - Zero `/-` and zero `-/` block comments (`--` line comments only).
  - Disallowed token scan (`sorry`, `admit`, `unsafe`, `axiom`, `partial`, `extern`, `macro`, `run_cmd`, `elab`, `native_decide`, `implemented_by`, `csimp`) outside comments: `0` hits; `#` appears exclusively in the 9 terminal `#print axioms` directives.
  - **Default asset-size cap:** `Solution.lean` is `255,522` bytes (`<= 256,000` bytes), passing `quality.boundary.check_content("solutions/FRL-410/v1/lean/Solution.lean", data)` with no size pin required.
  - Boundary content scan (`quality.boundary.BANNED`): zero hits, zero inline HTML, zero local absolute paths across all 11 package files.

---

## Clause-by-Clause Correspondence Against `question.json`

| Frozen clause (`question.json`) | Formal counterpart in `Solution.lean` | Audit verdict |
| --- | --- | --- |
| Fix $n \ge k \ge 2$ experts and labels, and integer mistake budget $r \ge 0$ | Quantified universally as `∀ {n k r : ℕ}, 2 ≤ k → k ≤ n → ...` across Targets 4–8 (and `∀ {n k : ℕ}, 2 ≤ k → k ≤ n → ...` in Target 9 for unknown $r^*$). | **Exact match.** |
| Oblivious adversary fixes arbitrary finite sequence of expert prediction vectors in $[k]^n$ and true labels in $[k]$; at least one fixed expert is wrong at most $r$ times | `ExpertVec n k := Fin n → Fin k`, `RoundData n k := ExpertVec n k × Fin k`, `Seq n k T := Fin T → RoundData n k`, `expertMistakes` (line 1296), `IsValidSeq n k r s := ∃ i : Fin n, expertMistakes s i ≤ r` (line 1299), and `ValidSeq n k r T` (line 1307), quantified over all `T : ℕ` (including `T = 0`). | **Exact match.** |
| Each round learner sees all current expert predictions, picks a label using history and private randomness, observes only a correctness bit | `PastHist n k t := Fin t → (ExpertVec n k × Fin k × Bool)`, `Hist n k t := PastHist n k t × ExpertVec n k`, `obsHist` (line 1331), `DetLearner n k := (t : ℕ) → Hist n k t → Fin k`, `BehavioralLearner n k` (line 1433), and general probability-space `RandLearner n k` (line 1567: arbitrary measurable space `(Ω, mΩ, P)` with `[IsProbabilityMeasure P]`, deterministic strategy family `strat : Ω → DetLearner n k`, measurable mistake counts). `BehavioralLearner.toRandLearner` (line 1636) realizes every behavioral learner on `Measure.infinitePi` with exact expectation equality (`toRandLearner_expectedMistakes`). | **Exact match (zero prose bridge).** |
| Learner knows $n, k, r$, but no bound on the number of rounds; $M(n, k, r)$ is the infimum over randomized learners of the supremum over all finite valid input sequences of expected total mistakes | `minimaxMistakes n k r := sInf { v : ℝ | ∃ L : RandLearner n k, ∀ T (s : ValidSeq n k r T), L.expectedMistakes s.1 ≤ v }` (line 1687). Upper bound constructs a single `A : BehavioralLearner n k` (embedded via `toRandLearner`) for all `T : ℕ` and `s : ValidSeq n k r T`; lower bound holds for every `L : RandLearner n k` (`checkedMatchingLowerBound`). | **Exact match.** |
| Tight asymptotic order of $M(n, k, r)$ jointly in $n, k, r$ with universal constants; unknown-$r$ extension mentioned in `meaning` | Target 8 (`checkedSharpCharacterization`) certifies both exact and simplified universal-constant bounds $\frac{1}{8} k \log_k n + \frac{1}{2} r \le M(n, k, r) \le \frac{128}{7} k \log_k n + 32 r \le 19 k \log_k n + 32 r$ for all $n \ge k \ge 2, r \ge 0$. Target 9 (`checkedBudgetAgnosticDoubling`) certifies the unknown-$r^*$ bound $483\,k\log_k n + 916\,r^*(s)$. | **Exact match (includes unknown-$r^*$ bonus).** |

---

## Certified Targets (`targets.json`, Exact Source Order)

| # | Checked Declaration (`FrontierRL.FallibleBanditExperts410.Certificate.*`) | Target Proposition | Mathematical Content Verified |
| --- | --- | --- | --- |
| 1 | `checkedBinaryEntropy` | `binaryEntropySpec` | Lemma 1: binary entropy symmetry, strict monotonicity on $[0, 1/2]$, two-sided bounds, gap $h(x) - h(x/8) \ge \max(\frac{7}{8}x\ln(1/x), \frac{1}{2}x)$, concavity on $[\frac{1}{4k}, \frac{1}{2}]$, and $\frac{k}{\ln k} \ge e > \frac{9}{4}$. |
| 2 | `checkedDiscreteInfoTheory` | `discreteInfoTheorySpec` | Lemma 2: finite-space entropy bounds, mutual information nonnegativity, conditional independence $\implies$ zero CMI, data processing inequality, and binary Fano-style lower bound $I(Z; B') \ge h(q) - h(\delta)$. |
| 3 | `checkedSingleRoundTradeoff` | `singleRoundTradeoffSpec` | Lemma 3: exact multiclass mismatch conservation $\sum_y \delta_y = 2\epsilon$ and single-round tradeoff $M \le \frac{128}{7}\frac{k}{\ln k} J + 32\epsilon$. |
| 4 | `checkedFiniteHorizonBayes` | `finiteHorizonBayesSpec` | Lemma 4: finite-horizon Bayesian upper bound $\le \frac{128}{7} k \log_k n + 32 r$ for any prior on `ValidSeq n k r T`. |
| 5 | `checkedFiniteHorizonMinimax` | `finiteHorizonMinimaxSpec` | Lemma 5: Von Neumann minimax + Kuhn conversion + padding giving a horizon-$T$ behavioral learner bounded by $\frac{128}{7} k \log_k n + 32 r$ on all lengths $L \le T$. |
| 6 | `checkedUnboundedHorizonUpper` | `unboundedHorizonUpperSpec` | Lemma 6: Cantor diagonalization / sequential compactness yielding a single unbounded-horizon behavioral learner and `minimaxMistakes n k r ≤ 128/7 * k * log_k n + 32 * r`. |
| 7 | `checkedMatchingLowerBound` | `matchingLowerBoundSpec` | Lemma 7: matching lower bound $\max(\frac{k-1}{2}\lfloor \log_k n \rfloor + \frac{k-1}{k} r, r)$ against every `RandLearner n k` and on `minimaxMistakes n k r`. |
| 8 | `checkedSharpCharacterization` | `sharpCharacterizationSpec` | Theorem 1: two-sided sharp minimax characterization $\frac{1}{8} k \log_k n + \frac{1}{2} r \le M(n, k, r) \le 19 k \log_k n + 32 r$ for all $n \ge k \ge 2, r \ge 0$. |
| 9 | `checkedBudgetAgnosticDoubling` | `budgetAgnosticDoublingSpec` | Corollary 2: budget-agnostic doubling learner achieving $483\,k\log_k n + 916\,r^*(s)$ for every finite sequence $s$ (both as `BehavioralLearner` and as `RandLearner`). |

---

## Honest Scope Notes

1. **Zero prose bridge:** Every mathematical step—including Von Neumann minimax, Kuhn's theorem, unbounded-horizon compactness, infinite-product probability-space realization (`Measure.infinitePi`), both lower bounds, and the unknown-$r^*$ doubling wrapper—is verified inside `Solution.lean`.
2. **Non-vacuity of `sInf`:** Because `checkedUnboundedHorizonUpper` exhibits an explicit `RandLearner` achieving $\le \frac{128}{7} k \log_k n + 32 r$ and `checkedMatchingLowerBound` shows every `RandLearner` suffers at least the lower bound on some finite valid sequence, the set in `minimaxMistakes n k r` is both nonempty and bounded below by a nonnegative number, so `sInf` is completely non-vacuous.
3. **External review status:** Independent human peer review and priority confirmation remain pending.

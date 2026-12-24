# Formal-to-Informal Correspondence Audit · FRL-478

This review audits `Solution.lean` (`2,233` lines, `104,538` bytes, SHA-256 `01a55765d3b1e8959a77d2560c57b846ae18e67fd9885aad75652523e41c620e`) line-by-line against the frozen specification in `questions/FRL-478/v1/question.json` (SHA-256 `5f3e066ac7e40e583bf69c59415eb1a29171423553e5dde2c0848864587e186d`).

## Independent Replay and Hygiene Verdict

**PASS (exact match, zero diff).**

- **Replay command:** Read-only in-memory call to `publication.certificates.compile_file` invoking pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`) with flags `--trust=0 -M3600 -j2 -DwarningAsError=true`.
- **Exit status:** `exit_code = 0`, empty `stderr`, zero warnings.
- **Receipt parity:** Exact diff `{}` against saved `verification.json` on all fields (`source_sha256`, `binary_sha256_on_review_host`, `mathlib_manifest_sha256`, `package_revisions`, `checks`, `axioms`, `stdout`, `stderr`, `exit_code`, `date`).
- **Target ordering:** All 6 certified targets in `targets.json` match the 6 `example` / `#print axioms` declarations at lines 2221–2233 of `Solution.lean` in exact order.
- **Axioms:** Strictly `["propext", "Classical.choice", "Quot.sound"]` across all 6 certified targets.
- **Hygiene & asset bounds:**
  - `set_option autoImplicit false` (line 13); only standard Mathlib imports (lines 1–11).
  - Token scan on proof body (pre-suffix, line comments stripped): zero occurrences of `sorry`, `admit`, `unsafe`, `axiom`, `axioms`, `partial`, `extern`, `run_cmd`, `macro`, `elab`, `native_decide`, `implemented_by`, `#`, or block comments `/-`.
  - Asset size `104,538` bytes `< 256,000` bytes (`250 KiB` limit), and `quality.boundary.check_content` passes with zero banned matches.

---

## Line-by-Line Correspondence Against `question.json`

| Frozen clause (`question.json`) | Formal counterpart in `Solution.lean` | Audit verdict |
| --- | --- | --- |
| Fix integers $n \ge 2$ and $k \ge 0$ known to the learner | `M (n k : ℕ) : ℝ` (line 55), `M_D (n k : ℕ) : ℝ` (line 58), quantified over `n k : ℕ` with `2 ≤ n` in `frl_478_disproof` (line 1905). Because the infimum over prediction rules is taken inside `(n, k)` in `M_enn` and `M_D_enn` (lines 49–53), rules may depend arbitrarily on both `n` and `k`. | **Exact match.** Note: `pairedAltRule` (line 156) is even anytime in `k`, making the deterministic upper bound strictly stronger than required. |
| In every round the adversary first supplies all $n$ binary expert predictions; learner sees them and past history and chooses any probability $p_t \in [0, 1]$ of label $1$, after which adversary supplies true binary label $y_t \in \{0, 1\}$ | `Advice n := Fin n → Bool` (line 23), `Round n := Advice n × Bool` (line 24), `Seq n := List (Round n)` (line 25), `ProbPred := { p : ℝ // 0 ≤ p ∧ p ≤ 1 }` (line 30), `ProbRule n := Seq n → Advice n → ProbPred` (line 31). At round `t : Fin σ.length`, `seqLoss` (line 43) supplies past history `σ.take t.1` and current advice `(σ[t]).1` before comparing against label `(σ[t]).2`. | **Exact match.** Improper/unrestricted protocol matches the `setup` and `boundary` clauses verbatim (the learner sees current advice before choosing $p_t \in [0, 1]$ and is not restricted to convex combinations over experts). |
| Expected mistake loss $|p_t - y_t|$; deterministic rules restrict $p_t$ to $\{0, 1\}$ | `boolToReal` maps `false ↦ 0`, `true ↦ 1` (line 27); `seqLoss A σ := ∑ t : Fin σ.length, \|(A (σ.take t.1) (σ[t]).1).1 - boolToReal (σ[t]).2\|` (lines 43–44); `DetRule n := Seq n → Advice n → Bool` (line 32) embedded via `detToProb` (lines 34–35), with `det_step_loss_eq` proving `\|boolToReal p - boolToReal y\| = 1[p ≠ y]`. | **Exact match.** |
| Admissible finite sequences: no preset horizon; some fixed expert wrong at most $k$ times | `Seq n := List (Round n)` allows arbitrary finite lengths `σ.length : ℕ`. `expertMistakesSeq σ i := σ.countP (fun r => r.1 i != r.2)` (line 37); `Admissible n k σ := ∃ i : Fin n, expertMistakesSeq σ i ≤ k` (line 40). For `n ≥ 1, k ≥ 0`, the empty sequence `[]` is admissible, so the index subtype is always nonempty. | **Exact match.** |
| $M(n, k)$ and $M_D(n, k)$ as infimum over prediction rules of worst-case cumulative expected mistake loss over admissible finite sequences (actual values, not replacing $M_D$ by $D$) | `worstLoss n k A := ⨆ σ : { σ // Admissible n k σ }, ENNReal.ofReal (seqLoss A σ.1)` (line 46); `M_enn n k := ⨅ A : ProbRule n, worstLoss n k A` (line 49); `M_D_enn n k := ⨅ A : DetRule n, worstLoss n k (detToProb A)` (line 52); `M n k := (M_enn n k).toReal` (line 55); `M_D n k := (M_D_enn n k).toReal` (line 58). | **Exact match (zero `ENNReal.toReal` pathology).** Using `ENNReal` avoids `Real.sSup` returning `0` on unbounded sets, and `M_enn_ne_top` / `M_D_enn_ne_top` (lines 490–496) prove finiteness for all `n ≥ 1, k ≥ 0`, so `.toReal` is exact. `det_lower_bound_one` (line 508) further proves `1 ≤ M_D n k` for all `n ≥ 2, k ≥ 0`, guaranteeing `Real.sqrt (M_D n k) ≥ 1 > 0`. |
| Does a single finite constant $C$ make $M(n, k) \le \frac{1}{2} M_D(n, k) + C\sqrt{M_D(n, k)}$ hold for all $n \ge 2$ and $k \ge 0$? | `frl_478_disproof : ¬ ∃ C : ℝ, ∀ n k : ℕ, 2 ≤ n → M n k ≤ (1 / 2 : ℝ) * M_D n k + C * Real.sqrt (M_D n k)` (lines 1905–1916), proved via `explicit_counterexample` (lines 1853–1903), plus quantitative divergence theorems `fixed_n_divergence_rate` (line 1920) and `quantitative_sqrt_log_n` (line 2026). | **Exact match.** Every `C : ℝ` (negative, zero, or positive) receives an explicit counterexample `(n, k)` with `2 ≤ n` and `1 ≤ k`, with zero weakened hypotheses or vacuous edge cases. |

---

## Certified Targets (`targets.json`, exact order)

| # | Declaration (`FrontierRL.ExpertHalving478.Certificate`) | Mathematical content verified |
| --- | --- | --- |
| 1 | `checkedProtocolAndDeterministicBound` (`protocolAndDeterministicBound`) | Nonnegativity of `M`, `M_D`; finiteness (`M_enn ≠ ⊤`, `M_D_enn ≠ ⊤`) for `n ≥ 1`; monotonicity `M ≤ M_D`; strict positivity `1 ≤ M_D` for `n ≥ 2`; Lemma 1 deterministic upper bound `M_D n k ≤ 2k + 2^n` and sharp complement-paired bound `M_D n k ≤ 2k + 2^(n-1) - 1`. |
| 2 | `checkedInvolutionAndFiniteLowerBound` (`involutionAndFiniteLowerBound`) | Previsible stopping-time characterization `t < tauN ↔ ∃ i, omegaMistakes ω i t < k`; pathwise admissibility of `stoppedSeq` for every `ω ∈ Omega n N`; single-bit label-flip involution identity `E[seqLoss A (stoppedSeq)] = (1/2) E[tauN]`; Lemma 2 finite-horizon randomized lower bound. |
| 3 | `checkedBinomialTailLimitAndLowerBound` (`binomialTailLimitAndLowerBound`) | Exact finite partial-sum recurrence `binomSeriesPart (j + 1) (M + 1) = binomSeriesPart j M - choose(M+1, j+1) * 2^{-(M+1)}`; Lemma 3 partial-sum limit `∑_{t < N} q t k → 2k`; Proposition 4 explicit randomized lower bound `k + ((2d + 1)/4)(1 - (1 - q(2k+2d, k))^(n-1)) ≤ M n k`. |
| 4 | `checkedElementaryBinomialBounds` (`elementaryBinomialBounds`) | Lemma 5(1) `1 - x ≤ exp(-x)`; Lemma 5(2) `exp(-2x) ≤ 1 - x` on `[0, 1/2]`; Lemma 6 central binomial lower bound `1/(2√r) ≤ 2^(-2r) choose(2r, r)`; Lemma 7 Gaussian ratio lower bound `choose(2r, r) exp(-2t²/r) ≤ choose(2r, r - t)` for `4t ≤ r`; Lemma 8 uniform tail lower bound `(1/3) exp(-2(A+1)²) ≤ q(2(m² + Am), m²)` for `A ≥ 1, m ≥ 4(A + 1)`. |
| 5 | `checkedMainDisproof` (`mainDisproof`) | Negation of the conjectured uniform square-root bound `¬ ∃ C : ℝ, ∀ n k, 2 ≤ n → M n k ≤ (1/2) M_D n k + C √(M_D n k)` together with the explicit counterexample `(n, k)` for every `C : ℝ`. |
| 6 | `checkedQuantitativeDivergence` (`quantitativeDivergence`) | Fixed-`n` divergence rate `limsup_{k → ∞} (M n k - (1/2) M_D n k) / √(M_D n k) ≥ A / (4√2)` and explicit quantitative `Ω(√(ln n))` scaling (`c = 1/64`, `N₀ = 2^130`). |

---

## Remaining Bridge and Honest Scope Notes

- **Formal bridge for the frozen question:** **None.** Every component of the binary question in `FRL-478/v1/question.json`—exact unrestricted protocol, arbitrary finite-horizon admissibility, exact real minimax values `M(n, k)` and `M_D(n, k)` (without replacing `M_D` by `D`), finiteness and positivity of `M_D`, complement-paired deterministic upper bound, finite-uniform involution randomized lower bound, binomial tail limits, elementary tail bounds, explicit counterexample for every `C : ℝ`, and quantitative `Ω(√(ln n))` divergence—is proved inside Lean 4.24.0 using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Minor technical notes:**
  1. In `rand_lower_bound_fin` (line 1291), the parameter `_hd : 1 ≤ d` is unused inside the finite-horizon proof (the finite-horizon inequality holds even at `d = 0`), while `rand_lower_bound` retains `hd : 1 ≤ d` to match Proposition 4 verbatim.
  2. `Solution.lean` directly formalizes the sharper complement-paired learner `pairedAltRule` (`M_D n k ≤ 2k + 2^(n-1) - 1`, matching Remark 1) and derives the unpaired bound `2k + 2^n` as a corollary, and proves Lemma 5(2) purely algebraically (`1 ≤ (1 + 2x)(1 - x) ≤ exp(2x)(1 - x)`) without calculus imports.
  3. Because the Lemma 2 lower bound averages over an oblivious finite-support distribution on `Admissible n k` and Lemma 1 holds pathwise for every admissible sequence, the disproof also extends verbatim to internally randomized learners facing an adaptive adversary (commentary only; `ProbRule` already matches `question.json` verbatim).
  4. Exact dynamic-programming tables for small `n` (`M_D(3, k) = 2k + 1`, `M_D(4, k) = 2k + 2`) and numerical evaluations of `D(n, k)` and `E[τ]/2` reported in `summary.md`, `manuscript.md` Section 6, and `exercise.md` are supplemental interpretive commentary outside the Lean certificate.
  5. Independent human peer review and priority confirmation remain pending.

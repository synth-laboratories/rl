# Formal-to-Informal Correspondence Audit · FRL-585

This review audits [`Solution.lean`](../Solution.lean) (`7,613` lines, `413,946` bytes, SHA-256 `06d5a049664e0c683050147fce2a36200a5638dc772af975907ef97911fc8b8f`) line-by-line against the frozen specification in `questions/FRL-585/v1/question.json` (SHA-256 `6ffc4e3b6405bc984c6851ead217058f9777430f3238d4c86a9877c361bff6bd`).

## Independent Replay, Hygiene, and Size Verdict

**PASS (exact match, zero diff; explicit boundary size pin required upon public promotion).**

- **Replay command:** Read-only in-memory call to `publication.certificates.compile_file` invoking pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`) with flags `--trust=0 -M3600 -j2 -DwarningAsError=true`.
- **Exit status & runtime:** `exit_code = 0`, empty `stderr`, zero warnings, completed in `101.5s`.
- **Receipt parity:** Exact diff `{}` against saved `verification.json` on every field (`source_sha256`, `binary_sha256_on_review_host`, `mathlib_manifest_sha256`, `package_revisions`, `checks`, `axioms`, `stdout`, `stderr`, `exit_code`).
- **Target ordering:** All 7 certified targets in `targets.json` match the 7 `example` / `#print axioms` declarations at lines 7600–7613 of `Solution.lean` in exact order.
- **Axioms:** Strictly `["propext", "Classical.choice", "Quot.sound"]` across all 7 certified targets.
- **Hygiene audit:**
  - `set_option autoImplicit false` (line 22); only standard Mathlib imports (lines 1–20).
  - Zero block comments (`/-` count = `0`) anywhere in `Solution.lean`.
  - Token scan on proof body (pre-suffix, line comments stripped): zero occurrences of `sorry`, `admit`, `unsafe`, `axiom`, `axioms`, `partial`, `extern`, `run_cmd`, `macro`, `elab`, `native_decide`, `implemented_by`, `csimp`, or `#`.
  - `quality.boundary.BANNED` regex scan: zero hits on `Solution.lean` and zero hits across all 7 editorial package files (`statement.md`, `summary.md`, `manuscript.md`, `exercise.md`, `report.txt`, `review/scope.md`, `review/literature.md`).
- **Asset-size note (`413,946` B > `256,000` B default cap):**
  - `Solution.lean` is `413,946` bytes (`7,613` lines), exceeding the default `250 * 1024 = 256,000` byte `asset_limit` in `quality/boundary.py`.
  - This size reflects a complete, self-contained formalization with zero prose bridge: iterated Markov-kernel trajectory measures (`Measure.compProd`), predictable-selector exponential supermartingale concentration, water-filling and greedy-epoch sample-path decompositions, exact Gaussian Radon–Nikodym likelihood ratios and Topsoe–Pinsker trajectory bounds, dyadic block bucketing, and nonstationary minimax lower bounds.
  - When promoted to public release, `Solution.lean` requires an explicit size and SHA-256 pin in `quality/boundary.py` (`asset_limit` and `check_content`), following the established precedent of `MOTS_PROOF` (`257,131` B), `REGRET_TAIL_PROOF` (`327,323` B), `PREDICTION_PROOF` (`334,835` B), `MANYOPTIMAL_PROOF` (`762,612` B), and `TRAJECTORY_PROOF` (`1,300,641` B).

---

## Line-by-Line Correspondence Against `question.json`

| Frozen clause (`question.json`) | Formal counterpart in `Solution.lean` | Audit verdict |
| --- | --- | --- |
| Integers $T \ge K \ge 3$ | `(K T : ℕ) (hK : 3 ≤ K)` and `K ≤ T` in `main_raw_ucb_near_minimax` (line 7298), `main_raw_ucb_near_minimax_exp_one` (line 7467), `frl_585_conjecture_proved` (line 7483), and `Certificate.*` (lines 7568–7593). | **Exact match.** |
| Partition $\mathcal{C}$ of $K$ arms with at least two nonempty blocks and at least one nonsingleton block | `BlockPartition K` (lines 33–38): `M : ℕ`, `block : Fin K → Fin M`, `surj : Function.Surjective block` (every block nonempty), `hM : 2 ≤ M`, and `h_nonsing : ∃ j : Fin M, 2 ≤ (Finset.univ.filter (fun i => block i = j)).card`. Nonsingleton arm count `C.K_ns` defined at lines 53–54. | **Exact match.** |
| Variation budget $v$ between zero and one ($v \in [0, 1]$) | `(v : ℝ)` with `0 ≤ v` and `v ≤ 1` in all main theorem statements (lines 7298–7593). Includes both endpoints $v = 0$ and $v = 1$. | **Exact match.** |
| Means $\mu_i(n) \in [0, 1]$ nonincreasing in trigger count $n \in \{1, \dots, T\}$, centered unit-sub-Gaussian noise, and $V_\nu(T) := \sum_{n=1}^{T-1} \max_i (\mu_i(n) - \mu_i(n+1)) \le v$ | `RottingInstance K T v` (lines 185–194): `μ : Fin K → Fin T → ℝ`, `P : Fin K → Fin T → Measure ℝ`, `prob : ∀ i n, IsProbabilityMeasure (P i n)`, `mem_Icc : ∀ i n, μ i n ∈ Set.Icc 0 1`, `antitone : ∀ i, Antitone (μ i)`, `mean_eq : ∀ i n, ∫ x, x ∂(P i n) = μ i n`, `subgaussian : ∀ i n, HasSubgaussianMGF (fun x => x - μ i n) 1 (P i n)` (Mathlib variance proxy $c = 1$, i.e. $\mathbb{E}[e^{\lambda(X - \mu)}] \le e^{\lambda^2/2}$), and `variation_le : variation μ ≤ v`. `variation` (line 111) sums `maxDrop μ n` (line 105) over `n ∈ Finset.range (T - 1)`; `maxDrop_eq_sup'` (line 166) verifies exact equality with `Finset.univ.sup'` of `μ i n - μ i (n+1)`. | **Exact match.** 0-indexed `Fin T` shifts $1$-indexed counts $\{1, \dots, T\}$ by $-1$; `Finset.range (T - 1)` sums pairs $(0, 1), \dots, (T - 2, T - 1)$, matching $n = 1, \dots, T - 1$. |
| Shared block clock from initial count $0$, incremented before reward draw; only chosen arm produces a reward conditional on past and choice | `triggerIdx` (line 576) maps `(h, i)` to `(i, blockCountTotal C (histActions h) (C.block i))` (prior block count $m - 1 \in \{0, \dots, T - 1\}$ on the $m$-th pull of block $C(i)$, corresponding to $1$-indexed updated count $m$). `rewardKernel` (line 591), `stepKernel` (line 611), and `trajMeasure` (line 639) build the exact conditional Markov trajectory law via `Measure.compProd`. | **Exact match.** |
| Offline sequence benchmark $J^\star_\nu(\mathcal{C}, T)$ from zero counts and expected policy regret $R(\pi, \nu, \mathcal{C}, T)$ | `seqBlockCountBefore` (line 477), `seqTotalMean` (line 528), `J_star` (line 532), `expectedTotalReward` (line 860), and `regret` (line 864). `expectedTotalReward_eq_integral_seqTotalMean` (line 883) and `regret_eq_integral_diff` (line 903) prove $R(\pi, \nu, \mathcal{C}, T) = J^\star_\nu(\mathcal{C}, T) - \mathbb{E}[\sum_t \mu_{I_t}(N_{C(I_t)}(t))]$. | **Exact match.** |
| Minimax benchmark $R^\star(\mathcal{C}, T, v)$ over causal randomized policies given $(\mathcal{C}, T, v)$ and noise proxy | `CausalPolicy K T` (lines 562–564: measurable Markov kernels `Hist K t → Kernel (Fin K)`), `worstRegret C v π := ⨆ ν, regret C π ν` (line 868), and `R_star C T v := ⨅ π : CausalPolicy K T, worstRegret C v π` (line 871). Nonemptiness and boundedness (`0 ≤ regret ≤ T`) are established at lines 912–954 (`zeroInstance`, `bddAbove_regret`, `bddBelow_worstRegret`). | **Exact match.** See technical note 1 below confirming exact equivalence with persistent-seed mixed causal policies. |
| RAW-UCB ($\pi_{\mathrm{RAW}}$): receives neither $\mathcal{C}$ nor $v$; pulls arms once in index order, then maximizes $\min_{1 \le h \le n_i(t-1)} (\hat{\mu}_i(t-1, h) + \sqrt{2 \log(2 t^5)/h})$, breaking ties by smallest index | `rawUCB` (line 1100) wraps `rawUCBStep` (line 1055), taking only `hK : 0 < K` (no `C`, no `v`; even `_ht : t < T` is unused). For `t < K` ($0$-indexed rounds $0, \dots, K - 1$), pulls `⟨t, hlt⟩`. For `t ≥ K`, maximizes `rawUCBIndex` (line 1049) via `selectArgmax` (line 999), whose spec `winsArgmax` (line 971) breaks ties by smallest `Fin K` index. `rawUCBWindowSet` (line 1042) selects the last $w$ pulls of arm $i$ (`armCountTotal a i < armCountUpTo a s i + w`), and `rawUCBWindowScore` (line 1045) uses `Real.sqrt (2 * Real.log (2 * ((t + 1 : ℕ) : ℝ) ^ 5) / (w : ℝ))` at $0$-indexed round $t$ ($1$-indexed round $t + 1$). | **Exact match.** |
| Target conjecture $\exists C > 0, b \ge 0,\; \forall (\mathcal{C}, T, v),\; \sup_{\nu : V_\nu(T) \le v} R(\pi_{\mathrm{RAW}}, \nu, \mathcal{C}, T) \le C [\log(2KT)]^b R^\star(\mathcal{C}, T, v)$ | `main_raw_ucb_near_minimax` (line 7298, $C = 1350, b = 2/3$), `main_raw_ucb_near_minimax_exp_one` (line 7467, $C = 1350, b = 1$), and `frl_585_conjecture_proved` (line 7483, existential statement). | **Exact match.** |

---

## Certified Targets (`targets.json`, exact order)

| # | Declaration (`FrontierRL.RottingRAW585.Certificate`) | Lines | Mathematical content verified |
| --- | --- | --- | --- |
| 1 | `checkedWaterFillingAndConcentration` (`waterFillingAndConcentration`) | 7498–7516 | Lemma 1 (water-filling optimal block allocation `m_star` and threshold `θ_star ∈ [0, 1]`) and Lemma 2 (`∑_{t ≥ K} P(¬ goodEventFull t) ≤ 1 / (4K)` for every causal policy). |
| 2 | `checkedRawUCBUpperBound` (`rawUCBUpperBound`) | 7518–7527 | Proposition 1: uniform RAW-UCB upper bound $36\sqrt{\log(2KT)}\sqrt{KT} + 14[\log(2KT)]^{1/3}(K_{\mathrm{ns}} v)^{1/3} T^{2/3}$ for all $3 \le K \le T$, $v \ge 0$, `C`, and `ν`. |
| 3 | `checkedGaussianPinskerAndStationaryLower` (`gaussianPinskerAndStationaryLower`) | 7529–7543 | Direct Gaussian trajectory Pinsker inequality for arbitrary causal Markov-kernel policies + Lemma 5 ($\frac{5}{24}\sqrt{KT} \le R^\star(\mathcal{C}, T, v)$). |
| 4 | `checkedDyadicBucketAndNonstationaryLower` (`dyadicBucketAndNonstationaryLower`) | 7545–7566 | Lemma 6(1) dyadic bucketing ($m^* k^* \le K_{\mathrm{ns}} < 2(\log_2 K) m^* k^*$) + Lemma 6(2) graph-aware nonstationary lower bound ($\frac{5}{288}(m^* k^* v)^{1/3} T^{2/3} \le R^\star(\mathcal{C}, T, v)$ for $v \ge 4\sqrt{m^* k^* / T}$). |
| 5 | `checkedMainNearMinimaxExplicit` (`mainNearMinimaxExplicit`) | 7568–7575 | Main theorem with explicit universal constants $C = 1350$ and $b = 2/3$. |
| 6 | `checkedMainNearMinimaxExpOne` (`mainNearMinimaxExpOne`) | 7577–7584 | Main theorem corollary with integer exponent $C = 1350$ and $b = 1$. |
| 7 | `checkedMainConjecture` (`mainConjecture`) | 7586–7593 | Existential conjecture statement matching `questions/FRL-585/v1/question.json` verbatim. |

---

## Remaining Bridge and Honest Scope Notes

- **Formal bridge for the frozen conjecture:** **None.** Every model component, concentration inequality, sample-path decomposition, KL/Pinsker lower bound, dyadic bucketing construction, and numeric bound is proved directly inside Lean 4.24.0 with standard axioms only.
- **Technical notes:**
  1. **Behavioral vs. persistent-seed randomized policies:** `CausalPolicy K T` formalizes behavioral causal Markov-kernel policies (`Hist K t → Kernel (Fin K)`). Because `deterministicPolicy` (line 568) is a special case of `CausalPolicy K T` and both Lemma 5 (`lemma_stationary_lower`, line 5573) and Lemma 6 (`lemma_nonstationary_lower`, line 7068) prove uniform finite-prior Bayes-regret lower bounds for *every* `π : CausalPolicy K T`, the exact same lower bounds hold by linearity/expectation for any mixture over an arbitrary probability space of deterministic causal policies (persistent internal randomness $\xi$). Thus $R^\star(\mathcal{C}, T, v)$ is identical under behavioral and mixed/persistent-seed representations.
  2. **Referee edge-case resolution verified in Lean:** Both subtle indexing points flagged during informal refereeing are cleanly resolved in `Solution.lean`: (a) `exists_greedy_epochs` (lines 3747–3761) proves `((M - 1 : ℕ) : ℝ) * ε ≤ ∑ n ∈ Finset.range (N - 1), drop n` with non-strict `≤`, handling $M = 1$ (e.g., stationary instances with $v > 0$) without empty-sum strict-inequality issues; and (b) `nonstatMu_admissible` (lines 6235–6449) bounds `variation (nonstatMu ...)` by summing strictly over `Finset.range (T - 1)`, cleanly covering the boundary case $m^* = 1$ and $B L = T$.
  3. **Logarithm base:** `Solution.lean` uses the natural logarithm `Real.log` throughout (matching both RAW-UCB's $\sqrt{2\log(2 t^5)/h}$ confidence radius and $\log(2 K T) \ge \log(18) > 1$). Replacing $\log$ by $\log_{b_0}$ for any base $b_0 > 1$ rescales $[\log(2KT)]^b$ by the fixed positive constant $(\ln b_0)^b$ and leaves the existential conjecture unchanged.
  4. **Independent review:** Independent human peer review and priority confirmation remain pending.

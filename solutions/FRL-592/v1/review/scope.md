# Formal-to-Informal Correspondence Audit · FRL-592

This review audits `Solution.lean` (`12,175` lines, `653,381` bytes, SHA-256 `9684fe2d5e0cad6bdc39e4580925b7387cde8da9683613b4f6096af1600087fb`) line-by-line against the frozen specification in `questions/FRL-592/v1/question.json` (SHA-256 `d036b22404725c49afe41d1ccdd2381dde70f73d7eba8802c8c2c8cabddd0529`).

## Independent Replay and Hygiene Verdict

**PASS on replay, axioms, correspondence, and text hygiene (with explicit asset-size cap note).**

- **Replay command:** Read-only in-memory call to `publication.certificates.compile_file` invoking pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`) with flags `--trust=0 -M3600 -j2 -DwarningAsError=true`.
- **Exit status & timing:** `exit_code = 0`, empty `stderr`, zero warnings, standalone compile duration `100.1s` on macOS arm64.
- **Receipt parity:** Exact diff `{}` against saved `verification.json` across every field (`source_sha256`, `binary_sha256_on_review_host`, `mathlib_manifest_sha256`, `package_revisions`, `checks`, `axioms`, `stdout`, `stderr`, `exit_code`, `command`, `lean`, `mathlib`, `platform`, `date`).
- **Target ordering:** All 6 certified targets in `targets.json` match the 6 `example` / `#print axioms` declarations at lines 12163–12175 of `Solution.lean` in exact order.
- **Axioms:** Strictly `["propext", "Classical.choice", "Quot.sound"]` across all 6 certified targets.
- **Hygiene audit:**
  - `set_option autoImplicit false` (line 18); only standard Mathlib imports (lines 1–16).
  - Block comments `/-`: `0` occurrences across the entire file.
  - Forbidden token scan on proof body (lines 1–12162, line comments `--` stripped): `0` occurrences of `sorry`, `admit`, `unsafe`, `axiom`, `axioms`, `partial`, `extern`, `run_cmd`, `macro`, `elab`, `native_decide`, `implemented_by`, `csimp`, or `#`.
  - Boundary text scan (`quality.boundary.BANNED`): `0` matches in `Solution.lean` and `0` matches across all 7 editorial package files.
- **Asset-size cap note (`653,381` B > `256,000` B default cap):**
  - Standalone `Solution.lean` is `653,381` bytes (`12,175` lines), exceeding the default `250 * 1024 = 256,000` byte `asset_limit` enforced by `quality/boundary.py` (`check_content` flags only the size bound after passing `_scan_text`).
  - Because `Solution.lean` is a fully self-contained constructive formalization of five nested randomized algorithms, exact discrete operational semantics, sub-distribution calculus, Hoeffding inequalities, and real-analytic convexity, promoting it to the public repository will require adding an explicit pinned `(size, digest)` exemption in `quality/boundary.py`, following the established precedent of `FRL-084` (`1,300,641` B), `FRL-086` (`334,835` B), `FRL-202` (`762,612` B), `FRL-318` (`327,323` B), and `FRL-321` (`257,131` B).

---

## Line-by-Line Correspondence Against `question.json`

| Frozen clause (`question.json`) | Formal counterpart in `Solution.lean` | Audit verdict |
| --- | --- | --- |
| $n \ge 2$ labelled items in an unknown strict total order $r_1 \succ \cdots \succ r_n$ | Items indexed by `Fin n` with `hn : 2 ≤ n`; `AdmissibleMatrix.gt : Fin n → Fin n → Prop` with `irrefl`, `trans`, `trichotomy` (lines 39–43); global ranking bijection `rankEquiv : Fin n ≃ Fin n` with `gt_rankEquiv_iff : P.gt (P.rankEquiv a) (P.rankEquiv b) ↔ a < b` (lines 332–363). | **Exact match.** 0-indexed `rankEquiv ⟨0, _⟩` is $r_1$, `rankEquiv ⟨k - 1, _⟩` is $r_k$, `rankEquiv ⟨k, _⟩` is $r_{k+1}$. |
| Known inputs $n$, $1 \le k \le \lfloor n/2 \rfloor$, and $\delta \in (0, 1/2)$; no access to order, comparison probabilities, or gap lower bound | `frl_592_main_theorem` (lines 12007–12025) and `mainShortlistCostTheorem` (lines 12141–12154) exhibit `alg : ∀ (n k : ℕ) (δ : ℝ), 2 ≤ n → 1 ≤ k → k ≤ n / 2 → 0 < δ → δ < 1 / 2 → SeqAlg n (Finset (Fin n))` quantified **outside** `∀ P : AdmissibleMatrix n`. `wrapperAlg` (line 11390) takes no `P` parameter whatsoever. | **Exact match.** Integer division `n / 2` in `ℕ` equals $\lfloor n/2 \rfloor$. Zero oracle or gap leakage is structurally enforced by the type signature. |
| Fixed comparison probabilities $p_{ij}$ with $p_{ij} + p_{ji} = 1$, $p_{ij} > 1/2$ when $i \succ j$, $\Delta_{ij} = |p_{ij} - 1/2|$, SST, and STI | `AdmissibleMatrix n` (lines 39–50): `prob_mem` ($p_{ij} \in [0, 1]$ for $i \ne j$), `skew` ($p_{ij} + p_{ji} = 1$ for $i \ne j$), `consistent` ($i \succ j \implies 1/2 < p_{ij}$), `sst` ($i \succ j \succ l \implies \max(p_{ij}, p_{jl}) \le p_{il}$), `sti` (distinct $i, j, l \implies |p_{il} - 1/2| \le |p_{ij} - 1/2| + |p_{jl} - 1/2|$). `delta i j := if i = j then 0 else |P.p i j - 1/2|` (line 118). | **Exact match.** Diagonal `P.p i i` is never constrained and never queried (`anchor_approx` lines 797–820 explicitly enforces `x ≠ bhat` and `y ≠ ahat`). |
| True top-$k$ set $\{r_1, \dots, r_k\}$ and per-item gaps $g_i$ ($\Delta_{i, r_{k+1}}$ for top-$k$, $\Delta_{r_k, i}$ otherwise) | `AdmissibleMatrix.topKSet k := Finset.univ.filter (fun i => P.rankOf i < k)` (line 365); `AdmissibleMatrix.gap k hk1 hkn i := if i ∈ P.topKSet k then P.delta i (P.rankEquiv ⟨k, hkn⟩) else P.delta (P.rankEquiv ⟨k - 1, by omega⟩) i` (lines 393–397). | **Exact match.** |
| Adaptive sequential queries of distinct pairs $(i, j)$ (repetition allowed), binary label favoring $i$ with probability $p_{ij}$ given history and pair | `QueryPair n := { q : Fin n × Fin n // q.1 ≠ q.2 }` (line 29); `SeqAlg n α` (lines 987–990) transitions via `step : State → PMF (α ⊕ (QueryPair n × (Bool → State)))`; `oraclePMF P q` (line 937) draws fresh `PMF.bernoulli (P.p q.1.1 q.1.2)` at every step in `runSteps` (lines 1011–1018). | **Exact match.** Distinctness is enforced at the type level; repeated queries to the same pair are permitted and draw fresh conditionally independent Bernoulli outcomes. |
| Unordered output set $\widehat{U}$; $\Pr_P(\widehat{U} = \{r_1, \dots, r_k\}) \ge 1 - \delta$ | Output type is `Finset (Fin n)` (unordered finite set); `execDist A P : PMF (Option (ℕ × α))` (line 1228); `successProb A P (P.topKSet k) := (execDist A P).toOuterMeasure { x | ∃ t, x = some (t, P.topKSet k) }` (line 1252); theorem certifies `ENNReal.ofReal (1 - δ) ≤ successProb A P (P.topKSet k)`. | **Exact match.** |
| Query count $\tau$ counts all queried labels until output, $\tau = \infty$ on nontermination; unconditional $\mathbb{E}_P[\tau] \le C \sum_{i=1}^n g_i^{-2}[\log(k/\delta) + \log\log(e^e/g_i)]$ including wrong-output runs | `tau (some (t, _)) = (t : ℝ≥0∞)`, `tau none = ⊤` (lines 1247–1249); `expectedCost A P := ∫⁻ x, tau x ∂(execDist A P).toMeasure` (line 1279), proved equal to `(∑' p, p.1 * haltProb A P p.1 p.2) + ⊤ * nontermProb A P` (line 1283). Natural log `Real.log` and `Real.exp (Real.exp 1)` match $e^e$ verbatim; theorem certifies `0 < C` (`C = 409216462857216`) and `expectedCost A P ≤ ENNReal.ofReal (C * ∑ i : Fin n, (P.gap k hk1 hkn i)⁻¹ ^ 2 * (Real.log ((k : ℝ) / δ) + Real.log (Real.log (Real.exp (Real.exp 1) / P.gap k hk1 hkn i))))`. | **Exact match.** Every terminating run (correct or incorrect) and every nonterminating branch is counted unconditionally. Verified zero off-by-one discrepancy in `runSteps`, `SeqAlg.query`, `SeqAlg.withBudget`, and `ProdAlg.withBudgetSucc`. |

---

## Certified Targets (`targets.json`, exact order)

| # | Declaration (`FrontierRL.ShortlistCost592.Certificate`) | Mathematical content verified |
| --- | --- | --- |
| 1 | `checkedStructuralAndAnchor` (`structuralAndAnchor`, line 12042) | Metric property of $\Delta$, PAC reduction composition (Lemma 2.3), and anchor gap bounds $\Delta_{\hat{a}, u^*} \le \epsilon$, $\Delta_{\hat{b}, v^*} \le \epsilon$ (Lemma 2.4(1)). |
| 2 | `checkedPacExtremeAndTopK` (`pacExtremeAndTopK`, line 12071) | `pacBest1` guarantee ($C_{\mathrm{best1}} = 391$, Lemma 3.1) and combined `pacTopKProd` guarantee ($C_{\mathrm{topk}} = 98{,}344{,}738$, Prop. 4.4). |
| 3 | `checkedElimRoundGuarantee` (`elimRoundGuarantee`, line 12093) | `elimRoundProd` with outcome-reversal symmetry: failure probability $\le \frac{13}{16}\delta'$, safety, good-event cost ($C_{\mathrm{round}} = 295{,}035{,}402$), and per-item elimination tail bound (Prop. 5.1). |
| 4 | `checkedBaseAlgorithmGuarantee` (`baseAlgorithmGuarantee`, line 12113) | Base Algorithm $\mathcal{A}$ (`baseAlgoProd`): $C_0 = 132{,}175{,}860{,}096$, failure probability $\le \delta'$, correctness on good sub-distribution, and good-event cost bound (Theorem 5.2). |
| 5 | `checkedIteratedLogConvexity` (`iteratedLogConvexity`, line 12130) | Strict convexity and Jensen inequality yielding $u > 1$ and $H\log\log(e^e u) \le 4 L$ (Lemma 6.1). |
| 6 | `checkedMainShortlistCostTheorem` (`mainShortlistCostTheorem`, line 12141) | Full resolution of FRL-592: explicit universal constant $C_{\mathrm{main}} = 409{,}216{,}462{,}857{,}216$, single algorithm `wrapperAlg` taking only $(n, k, \delta)$, $\Pr_P(\widehat{U} = S^*) \ge 1 - \delta$, and unconditional $\mathbb{E}_P[\tau] \le C \sum_i g_i^{-2}[\log(k/\delta) + \log\log(e^e/g_i)]$. |

---

## Remaining Bridge and Honest Scope Notes

- **Formal bridge for the frozen question:** **None.** Every clause of `FRL-592/v1/question.json` is formalized and verified directly in Lean 4 with standard axioms only. There are no weakened hypotheses, no vacuous edge cases (e.g., $n = 2, k = 1$ works cleanly), and no unformalized prose claims required by the theorem.
- **Minor implementation details noted during audit:**
  1. *0-indexed rounds and phases:* `baseAlgoProd` and `wrapperAlg` index rounds/phases by `r, m : ℕ` starting at `0`, aligning exactly with 1-indexed $r + 1$ and $m + 1$ in `manuscript.md` (`baseEps r = 2^{-(r+2)}`, `baseDelta δ' r = δ'/(2(r+1)^2)`, `wrapperB n k δ m = 2^m B_1`, `wrapperDelta δ m = δ/(4(m+1)^2)`).
  2. *Elementary rational Basel bound:* Instead of invoking $\sum_{r=1}^\infty r^{-2} = \pi^2/6$, `Solution.lean` proves the self-contained telescoping upper bound $\sum_{r=1}^\infty r^{-2} \le 7/4$ (`tsum_inv_sq_succ_le`), yielding $\Pr(\mathcal{E}_{\mathrm{safe}}^c) \le \frac{91}{128}\delta' < \delta'$ in `baseAlgo_guarantee` and $\Pr(\widehat{U} \ne S^*) \le \frac{7}{16}\delta < \delta$ in `wrapperAlg_guarantee`.
  3. *Direct threshold $m_0$:* In `wrapperAlg_guarantee`, the threshold `m_0 := Nat.ceil (Real.log u / Real.log 2) + 4` (corresponding to $m_1 = m_0 + 1 = \lceil \log_2 u \rceil + 5$ in 1-indexed notation) is used directly rather than passing through the minimal $m^* \le m_1$, giving the identical bound $3 B_{m_0} < 3096 C_0 L = C_{\mathrm{main}} L$.
  4. *Defensive type-safety guards off the good event:* `elimRoundCoreProd` (lines 9464–9476) returns `(∅, ∅)` if `T_hat` or `S \ T_hat` were empty or `a_hat = b_hat` (impossible on the good event `IsPACTopK`), and `baseBody` (lines 10030–10040) uses a 1-query dummy step on inactive states unreachable under `whileLoopActive`. All branches query only distinct pairs `QueryPair n` and respect the exact operational semantics.
  5. *Public asset-size exemption:* `Solution.lean` (`653,381` B) exceeds the default `256,000` B cap in `quality/boundary.py` and requires a pinned size/digest exemption upon publication, matching existing large Lean certificates (`FRL-084`, `FRL-086`, `FRL-202`, `FRL-318`, `FRL-321`).
  6. Independent human peer review and priority confirmation remain pending.

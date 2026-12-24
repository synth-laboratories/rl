# Formal-to-Informal Correspondence Audit · FRL-560

This review audits `Solution.lean` (`14,319` lines, `849,271` bytes, SHA-256 `747bd4cc83c9bba428a4d51ffb6673d96b0cb2b85f070930cacf25892315c35a`) against the frozen specification in `questions/FRL-560/v1/question.json` (SHA-256 `3445a9951cffadbc011c248315fbb070673eb0c3627893081005abe4ebe73db7`).

## Independent Replay and Hygiene Verdict

**PASS (exact cryptographic replay, zero warnings, standard axioms only; asset-size exception noted below).**

- **Replay command:** Read-only call to `publication.certificates.compile_file` invoking pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`) with flags `--trust=0 -M3600 -j2 -DwarningAsError=true` (`2m49s` wall time on macOS arm64).
- **Exit status:** `exit_code = 0`, empty `stderr`, zero warnings.
- **Receipt parity:** Exact match against saved `verification.json` on `source_sha256` (`747bd4cc83c9bba428a4d51ffb6673d96b0cb2b85f070930cacf25892315c35a`), `lean`, `mathlib`, `checks`, `axioms`, `stdout`, `stderr`, and `exit_code`.
- **Target ordering:** All 8 certified targets in `targets.json` match the 8 `example` / `#print axioms` declarations at lines 14304–14319 of `Solution.lean` in exact order.
- **Axioms:** Strictly `["propext", "Classical.choice", "Quot.sound"]` across all 8 certified targets (zero `sorryAx`, zero custom axioms).
- **Hygiene audit:**
  - `set_option autoImplicit false` (line 24); standard Mathlib imports only (lines 1–22).
  - Block comments `/-`: **0 hits** (line comments `--` only).
  - Forbidden tokens (`sorry`, `admit`, `unsafe`, `axiom`, `axioms`, `partial`, `extern`, `run_cmd`, `macro`, `elab`, `native_decide`, `implemented_by`, `csimp`, `#` outside the 8 terminal `#print axioms` lines): **0 hits**.
  - Boundary text scan (`quality.boundary._scan_text` / `quality.boundary.BANNED`): **0 hits (PASS)**.
- **Asset-size note (`quality.boundary` default cap):** Standalone `Solution.lean` is **`849,271` bytes** (`14,319` lines), which exceeds the default `256,000`-byte (`250 KiB`) `asset_limit` in `quality/boundary.py`. This size reflects the self-contained formalization of both halves of the minimax theorem across all $p \in [1, \infty]$ (weak-variance duality, finite-net Lugosi–Mendelson concentration, two-stage clipped Bernstein/Minkowski/Fubini tail estimation, coordinatewise head MoM, exact-variance 2- and 3-point distribution families, finite-horizon adaptive trajectory likelihood ratios, hypercube posterior factorization, rearrangement inequality, and conditional Chebyshev) in a single standalone file. In `quality/boundary.py`, larger certified single-file proofs carry explicit pinned size exceptions (e.g., `FRL-084` at `1,300,641` bytes and `FRL-202` at `762,612` bytes); publication integration of `FRL-560` will require an analogous pinned entry in `quality/boundary.py`.

---

## Line-by-Line Correspondence Against `question.json`

| Frozen clause (`question.json`) | Formal counterpart in `Solution.lean` | Audit verdict |
| --- | --- | --- |
| $K \ge 1$ queries, $J \ge 1$ judges, known costs $c_j > 0$, range $R > 0$, confidence $\delta \in (0, 1/4]$, norm parameter $p \in [1, \infty]$ | `hK : 0 < K`, `hJ : 0 < J`, `hR : 0 < R`, `hδ0 : 0 < δ`, `hδ4 : δ ≤ 1 / 4`, `hc : ∀ j, 0 < c j`, `p : LpParam` (`.finite q hq` with `1 ≤ q` or `.infty`, lines 40–42). | **Exact match.** |
| Fixed variance array $\sigma^2 \in (0, R^2/8]^{K \times J}$; model class $\mathcal{P}(\sigma, R)$ of bounded laws on $[0, R]$ with common query means $s_k$ and exact variances $\sigma_{kj}^2$ | `hσ : ∀ k j, 0 < σ2 k j`, `hσ8 : ∀ k j, σ2 k j ≤ R ^ 2 / 8`; `ModelInstance σ2 R` (lines 968–974) stores `law : Fin K → Fin J → Measure ℝ`, `isProb`, `support_Icc : ∀ k j, ∀ᵐ x ∂(law k j), x ∈ Set.Icc 0 R`, `mean : Fin K → ℝ`, `mean_eq`, and `var_eq`. | **Exact match.** Nonemptiness of `ModelInstance σ2 R` for all $\sigma_{kj}^2 \in (0, R^2/8]$ is constructively witnessed by `symModel` (Lemma L1) and `baseLaw3` (Lemma L2). Note `upperBound` does not even require `hσ8`, strictly strengthening that half. |
| Adaptive (possibly randomized) query–judge selection with conditionally fresh draws from $P_{kj}$, pathwise budget $\sum c_{j_t} \le B$, integer sample counts, measurable estimator $\widehat{s}$ | `AdaptiveAlg K J B c hJ` (lines 1027–1037) with seed probability space `(Ω : Type, instMeas, μΩ, instProb)`, horizon `Tmax = ⌊B / cMin⌋` (line 738), measurable causal action maps `query t : Ω × (Fin t.1 → ℝ) → QueryAction K J` (`.stop` or `.ask k j`), pathwise `budget_le` summing `stepCost` over `Fin Tmax` $\le B$, measurable `est`, and recursive Markov-kernel transcript measure `trajLaw` (`prefixLaw` via `⊗ₘ` and `oracleKernel`, lines 1041–1119). | **Faithful match (canonical representation; see scope notes below).** Since every `.ask k j` costs at least `cMin > 0`, any pathwise budget-$B$ algorithm makes at most `Tmax = ⌊B / cMin⌋` queries; internal randomization is represented upfront in `(Ω, μΩ)`. Upper-bound algorithms (`packSched` + `nonAdaptiveAlg`, lines 2006, 3967) are strictly contiguous non-adaptive integer schedules asking before stopping once. |
| Minimax radius $Q_{p, \delta}(B, \sigma, c, R) = \inf_{\mathcal{A}:\,\mathrm{cost} \le B} \inf\{r \ge 0 : \sup_{P \in \mathcal{P}(\sigma, R)} \Pr_{P, \mathcal{A}}(\|\widehat{s} - s(P)\|_p > r) \le \delta\}$ | `failProb P A p r = (trajLaw P A {z | r < lpNorm p (A.est z - P.mean)}).toReal` (lines 1122–1124); `AchievableRadius` (`0 ≤ r ∧ ∃ A, ∀ P, failProb P A p r ≤ δ`, lines 1126–1129); `Q_minimax = sInf {r | AchievableRadius ... r}` (lines 1131–1133). | **Exact match.** Uses strict `>` (`r < lpNorm ...`); `inf_A inf {r ≥ 0 : sup_P ... ≤ δ}` equals `sInf {r ≥ 0 : ∃ A, ∀ P, ... ≤ δ}`; nonemptiness and boundedness below by `0` are proved in `achievableRadius_trivial`, `Q_minimax_le`, `le_Q_minimax` (lines 1135–1176). |
| Query-wise minimum cost–variance products $w_k$, cheapest optimal judge $j^*(k)$ with cost $c_k^*$, sorted order $\pi$, functionals $\mathcal{E}_p(w)$, $\mathcal{C}_p(w)$, $\Psi_{p, \delta}(B, w)$, and explicit large-budget range $(\star)$ | `wVec` (line 659), `optJudges`, `jStar`, `cStar` (lines 672–688), `exists_antitone_perm` & `antitone_comp_perm_eq` (lines 740–847), `lam` (line 849, 0-indexed `idx + 1` matches 1-indexed $r$), `E_func` (line 872), `C_func` (line 889), `Psi` (line 896), `LargeBudget` with $C_0 = 520$ (line 899), and `Psi_eq_of_antitone` (line 923). | **Exact match.** `mainTheorem` quantifies universally over every antitone `perm : Equiv.Perm (Fin K)` satisfying `LargeBudget`, covering all tie-breaking orders cleanly. |
| Matching two-sided bounds with constants uniform in $(K, J, p, \delta, R, c, \sigma^2, B)$ while $K, p, \log(1/\delta)$ vary arbitrarily with $B$ | `mainTheorem` (lines 14286–14299) certifies `(1 / 1500) * Psi ≤ Q_minimax ∧ Q_minimax ≤ 5600 * Psi` under `LargeBudget` with pure numerical constants `520`, `1 / 1500`, `5600`. | **Exact match.** Zero hidden dependencies, zero extra restrictions on $\delta \in (0, 1/4]$ or scaling of $(K, p, \log(1/\delta))$. |

---

## Certified Targets (`targets.json`, exact order)

| # | Declaration (`FrontierRL.FRL560.Certificate`) | Mathematical content verified |
| --- | --- | --- |
| 1 | `checkedWeakVarBound` (`weakVarBound`) | Lemma U1 (upper-bound direction): $\sqrt{\sum_{k \in S} u_k^2 a_k^2} \le \|a\|_{q(p), S}$ for all $u \in B_{p^*}(S)$ and $p \in [1, \infty]$. |
| 2 | `checkedLugosiMendelsonBound` (`lugosiMendelsonBound`) | Lemma U2: finite-net Lugosi–Mendelson median-of-means $\ell_p$ deviation bound ($1 \le q < \infty$) with Rademacher complexity term and weak-variance term. |
| 3 | `checkedHeadMoMBound` (`headMoMBound`) | Lemma U4: non-uniform coordinatewise median-of-means $\ell_\infty$ bound on head $H = \{\pi(1), \dots, \pi(m)\}$ with failure probability $\le \delta_H$. |
| 4 | `checkedUpperBound` (`upperBound`) | Complete upper bound $Q_{p, \delta}(B, \sigma, c, R) \le 5600\,\Psi_{p, \delta}(B, w)$ across all $p \in [1, \infty]$ under `LargeBudget`. |
| 5 | `checkedConfidenceLowerBound` (`confidenceLowerBound`) | Proposition L4: adaptive confidence lower bound $0.15\sqrt{\log(1/\delta)/B}\,\mathcal{C}_p(w) \le Q_{p, \delta}$ across all $p \in [1, \infty]$ (via Lemma L1 for $p \le 2$ and fixed-base Lemma L2 for $p > 2$). |
| 6 | `checkedExpectationLowerBound` (`expectationLowerBound`) | Propositions L5–L7 combined: adaptive expectation lower bound $\frac{1}{256\sqrt{6}}\,\mathcal{E}_p(w)/\sqrt{B} \le Q_{p, \delta}$ across all $p \in [1, \infty]$. |
| 7 | `checkedLowerBound` (`lowerBound`) | Complete adaptive lower bound $\frac{1}{1500}\,\Psi_{p, \delta}(B, w) \le Q_{p, \delta}(B, \sigma, c, R)$ across all $p \in [1, \infty]$. |
| 8 | `checkedMainTheorem` (`mainTheorem`) | Full two-sided sharp minimax characterization $\frac{1}{1500}\,\Psi_{p, \delta}(B, w) \le Q_{p, \delta}(B, \sigma, c, R) \le 5600\,\Psi_{p, \delta}(B, w)$. |

---

## Remaining Bridge and Honest Scope Notes

- **Formal bridge for the frozen theorem:** **None** on mathematical content; four routine representation conventions in `AdaptiveAlg` and helper targets are recorded transparently:
  1. **Canonical fixed-horizon representation (`Tmax = ⌊B / cMin⌋`):** Because every query costs at least $c_{\min} > 0$, any pathwise budget-$B$ algorithm makes at most $T_{\max}$ queries. Representing `.stop` as a zero-cost action returning a deterministic dummy observation `0` (`Measure.dirac 0`) without forbidding a subsequent `.ask` strictly enlarges the class of adaptive algorithms (so the lower bound is strictly stronger), while every upper-bound schedule (`packSched`) issues all its queries contiguously before stopping permanently.
  2. **Seed universe (`Ω : Type`):** `AdaptiveAlg.Ω` lives in universe `Type 0`, which encompasses all standard probability spaces (finite sets, $\mathbb{N}$, $[0, 1]$, $\mathbb{R}$, $\mathbb{R}^{\mathbb{N}}$, and all Polish/standard Borel spaces).
  3. **Pathwise budget domain (`x : Fin Tmax → ℝ`):** `AdaptiveAlg.budget_le` requires total cost $\le B$ for all observation tuples $x \in \mathbb{R}^{T_{\max}}$ rather than only $x \in [0, R]^{T_{\max}}$. Any algorithm obeying the budget constraint on $[0, R]^{T_{\max}}$ extends canonically to $\mathbb{R}^{T_{\max}}$ (e.g., by clamping observations to $[0, R]$ or stopping upon an out-of-range input) with identical transcript law under every $P \in \mathcal{P}(\sigma, R)$.
  4. **Helper Lemma U1 direction:** `weakVarBound` certifies the upper inequality $\sqrt{\sum_{k \in S} u_k^2 a_k^2} \le \|a\|_{q(p), S}$ (the direction used in `lugosiMendelsonBound` and `upperBound`), whereas `manuscript.md` also notes the trivial attainability of equality.
- **Written-only remarks outside Lean:** Section 5 of `manuscript.md` discusses sharpness of the large-budget sample-count threshold $(\star)$ (spike-law lower-bound intuition showing why $B \gtrsim \sum c_{\pi(r)}^*(\min(p, \log(er)) + \log(1/\delta))$ is structurally necessary when $\sigma \ll R$) and numerical demonstrations; these supplementary discussions lie outside `Solution.lean` and are not required for Theorem 1.
- **Publication-gate reminder:** Because `Solution.lean` is `849,271` bytes (`> 256,000` bytes default cap), integrating it into the public repository requires a pinned size entry in `quality/boundary.py` analogous to `FRL-084` (`1,300,641` bytes) and `FRL-202` (`762,612` bytes).
- Independent human peer review and priority confirmation remain pending.

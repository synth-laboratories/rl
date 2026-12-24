# Formal-to-Informal Correspondence Audit · FRL-582

This review audits `Solution.lean` (`2,741` lines, `126,233` bytes, SHA-256 `704ae3de9013d93e94970534cbc951dd6f421cebed1f546917d26690e130df93`) line-by-line against the frozen specification in `questions/FRL-582/v1/question.json` (SHA-256 `c0b011250e61ddd248f3102c21635ddb3a249c5ed12f97de7dd835a84913054f`).

## Independent Replay and Hygiene Verdict

**PASS (exact match, zero diff).**

- **Replay command:** Read-only in-memory call to `publication.certificates.compile_file` invoking pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`) with flags `--trust=0 -M3600 -j2 -DwarningAsError=true`.
- **Exit status:** `exit_code = 0`, empty `stderr`, zero warnings.
- **Receipt parity:** Exact diff `{}` against saved `verification.json` on all fields (`source_sha256`, `binary_sha256_on_review_host`, `mathlib_manifest_sha256`, `package_revisions`, `checks`, `axioms`, `stdout`, `stderr`, `exit_code`).
- **Target ordering:** All 6 certified targets in `targets.json` match the 6 `example` / `#print axioms` declarations at lines 2730–2741 of `Solution.lean` in exact order.
- **Axioms:** Strictly `["propext", "Classical.choice", "Quot.sound"]` across all 6 certified targets.
- **Hygiene & asset bounds:**
  - `set_option autoImplicit false` (line 11); only standard Mathlib imports (lines 1–9).
  - Token scan on proof body (pre-suffix, comments stripped): zero occurrences of `sorry`, `admit`, `unsafe`, `axiom`, `axioms`, `partial`, `extern`, `run_cmd`, `macro`, `elab`, `native_decide`, `implemented_by`, `dbg_trace`, `#`, or block comments `/-`.
  - Asset size `126,233` bytes `< 256,000` bytes (`250 KiB` limit), and `quality.boundary.check_content` passes with zero banned matches.

---

## Line-by-Line Correspondence Against `question.json`

| Frozen clause (`question.json`) | Formal counterpart in `Solution.lean` | Audit verdict |
| --- | --- | --- |
| Finite rational probability tables $q^0, (q^k)_k$, weakly ordered nonnegative action costs, nonnegative inspection costs, customer rewards, threshold $\tau$; all table dimensions may grow | `ContractInstance` (lines 21–30): `n m r : ℕ`, `q0 : Fin n → Fin m → ℚ`, `qk : Fin m → Fin n → Fin r → ℚ`, `c : Fin n → ℚ`, `gamma : Fin m → ℚ`, `R : Fin m → Fin r → ℚ`, `tau : ℚ`. `ValidInstance` (lines 32–46) enforces `0 < J.n`, `0 < J.m`, `0 < J.r`. | **Exact match.** 0-indexed `Fin n`, `Fin m`, `Fin r` preserve all linear orders (`i < i'`, `a < b`). |
| Nonnegative rows summing to one in $q^0$ and every $q^k$ | `ValidInstance` (lines 36–37, 40–41): `∀ i k, 0 ≤ J.q0 i k`, `∀ i, ∑ k, J.q0 i k = 1`, `∀ k i j, 0 ≤ J.qk k i j`, `∀ k i, ∑ j, J.qk k i j = 1`. Reduction image additionally proves strict positivity (`0 < J.q0 i k`, `0 < J.qk k i j`, lines 851–866, 1204–1294). | **Exact match (strictly stronger on reduction image).** |
| Weak MLRP in given row and column orders: for $i < i'$ and $a < b$, $q_{i, a} q_{i', b} \ge q_{i, b} q_{i', a}$ | `ValidInstance` (lines 38–39, 42–43): `J.q0 i b * J.q0 i' a ≤ J.q0 i a * J.q0 i' b` and `J.qk k i b * J.qk k i' a ≤ J.qk k i a * J.qk k i' b` for all `i < i'` and `a < b`. | **Exact match.** Direction verified verbatim; checked for both `q0` (identical rows) and every `qk` (`qk0Main_antitone`, lines 817–849). |
| Weakly ordered nonnegative provider action costs and nonnegative inspection costs | `ValidInstance` (lines 44–46): `∀ i, 0 ≤ J.c i`, `∀ i i', i ≤ i' → J.c i ≤ J.c i'`, `∀ k, 0 ≤ J.gamma k`. Main reduction additionally proves `c 0 = 0`, strict monotonicity `i < i' → c i < c i'` (lines 868–901), and uniform `gamma k = 1` across all instances including degenerate cases (lines 783, 1141). | **Exact match (strictly stronger on reduction image).** Note: `c 0 = 0` and `expPay ≥ 0` also make provider individual rationality (`providerPayoff ≥ 0`) automatic at every best response. |
| Real committed contracts $p_k \in [0, 1]$, $s_k \ge 0$, $0 \le t_{k, j} \le s_k$ | `Contract` (lines 48–51): `p : Fin m → ℝ`, `s : Fin m → ℝ`, `t : Fin m → Fin r → ℝ`. `FeasibleContract` (lines 53–56): `0 ≤ C.p k ∧ C.p k ≤ 1`, `0 ≤ C.s k`, `0 ≤ C.t k j ∧ C.t k j ≤ C.s k`. Soundness quantifies over **all** real feasible contracts; YES witnesses additionally satisfy `DeterministicRationalContract` (lines 58–61). | **Exact match.** |
| Expected customer reward counted even when $j$ is unobserved; expected transfer $(1 - p_k) s_k + p_k \sum_j q^k_{i, j} t_{k, j}$; expected inspection cost $\sum_k q^0_{i, k} \gamma_k p_k$ | `expReward` (lines 63–64), `expPay` (lines 66–68), `expInsp` (lines 70–71), `expCost` (lines 73–74), `actionUtility` (lines 76–77). Rational tables are coerced faithfully to `ℝ`. | **Exact match.** |
| Provider maximizes expected transfer minus action cost, with ties favoring the customer; endogenous action choice | `providerPayoff` (lines 79–80), `IsBestResponse` (lines 82–83), `bestResponses` (lines 85–87), `bestResponses_nonempty` (lines 94–100), `inducedUtility` (lines 102–106: `Finset.sup'` over the nonempty finite set `bestResponses J C`). | **Exact match.** Note: even mixed best responses cannot exceed `max_{i ∈ A*(C)} U(C; i)`. |
| Utility threshold test $\max_{C \in \mathcal{C}} U(C) \ge \tau$ with binary-encoded rational inputs | `reduceX3C` (lines 1199–1202) and `full_reduction_complete_sound_gap` (lines 2433–2575) prove `HasExactCover I ↔ ∃ C, FeasibleContract C ∧ (J.tau : ℝ) ≤ inducedUtility J C`, exact attainment `IsGreatest ... J.tau` and `supUtility J = J.tau` on YES instances, universal strict separation `inducedUtility J C < J.tau - 1 / (6 * J.m^2)` and `supUtility J < J.tau - 1 / (6 * J.m^2)` on NO instances, and linear-in-$M$ unary bounds `RatBounded` on every reduced numerator ($\le \max(1, 3072 M)$) and denominator ($\le \max(2, 128 M)$) (lines 188–221, 983–1130, 1204–1294). | **Exact match (self-contained attainment).** Because YES instances achieve `IsGreatest` at $\tau$ and NO instances satisfy `supUtility < τ - 1/(6m^2)`, equivalence holds identically for $\max$, $\sup$, and $\exists C$ without invoking any external attainment theorem. |

---

## Certified Targets (`targets.json`, exact order)

| # | Declaration (`FrontierRL.CommittedNegativeInspection582.Certificate`) | Mathematical content verified |
| --- | --- | --- |
| 1 | `checkedSingleSignalAndPhiBounds` (`singleSignalAndPhiBounds`) | Lemmas 1, 2(1–4), and 3: single-signal deduction lower bound $\Phi(x_0 - x_1) \le s - \frac{1}{2}(x_0 + x_1) + p$, coercivity, anchor bound at $32$, concavity margin on $[-1, 1]$, super-unit tail, pair excess nonnegativity $\Delta \ge 0$, and quantitative binary rounding $\min(|a|, |a - 1|) \le 2\Delta + \eta$. |
| 2 | `checkedMainReductionValid` (`mainReductionValid`) | Lemma 4 for `reduceX3CMain`: exact dimensions $n = 2(M + 3q) + 3$, $m = 2M + 2$, $r = 2$, `ValidInstance`, strict positivity of $q^0, q^k$, $c_0 = 0$, strictly increasing costs $c$, uniform $\gamma_k = 1$, nonnegative outcome-monotone rewards $R_{k, j}$ in $j$, and exact `RatBounded` numerator/denominator bounds. |
| 3 | `checkedMainCompleteness` (`mainCompleteness`) | Completeness and exact attainment on main YES instances: explicit feasible `DeterministicRationalContract` witness achieving `inducedUtility = tau`, together with `IsGreatest ... tau`. |
| 4 | `checkedMainSoundnessGap` (`mainSoundnessGap`) | Non-target action isolation ($\le \tau - \frac{11}{8} < \tau - \frac{1}{24M^2}$), universal upper bound $U(C) \le \tau$, quantitative rounding from $U(C; i^*) \ge \tau - \frac{1}{24M^2}$ to `HasExactCover`, and universal NO strict gap $U(C) < \tau - \frac{1}{24M^2}$. |
| 5 | `checkedFullReductionTheorem` (`fullReductionTheorem`) | Theorem 1 and Corollary 2 across **all** `X3CInstance` (including degenerate $q = 0$ and $M < q$): uniform $r = 2, \gamma_k = 1$, `ValidInstance`, $n \le 8M + 3$, $m \le 2M + 2$, strict positivity, nonnegative outcome-monotone $R$, linear-in-$M$ `RatBounded` bounds (`max 1 (3072*M)`, `max 2 (128*M)`), exact YES/NO equivalence, YES attainment + `supUtility = tau`, NO strict gap `< tau - 1/(6*m^2)` for both `inducedUtility` and `supUtility`, and additive $\frac{1}{12 m^2}$-inapproximability separation. |
| 6 | `checkedQuadraticPolynomialFormulation` (`quadraticPolynomialFormulation`) | Proposition 1 real quadratic disjunction equivalence (`quadratic_existential_equiv`) and X3C `Finset`/indicator equivalence (`hasExactCover_iff_indicator`). |

---

## Remaining Formal-to-Informal Bridge and Honest Scope Notes

Unlike an unconditional impossibility proof, FRL-582 asks a polynomial-time decidability question ($\mathsf{CNI\text{-}UT} \in \mathbf{P}$). The following standard complexity-theoretic bridges connect the machine-checked mathematical reduction in `Solution.lean` to the complexity-theoretic conclusion in `manuscript.md`:

1. **Polynomial-time Turing-machine / RAM execution of $\mathcal{R}$:** `Solution.lean` defines `reduceX3C` explicitly by elementary closed-form formulas and certifies exact polynomial output dimensions ($n \le 8M + 3$, $m \le 2M + 2$, $r = 2$) and linear-in-$M$ unary rational bounds on every reduced numerator and denominator. The standard observation that evaluating these formulas (via one backward suffix pass per column) runs in deterministic time $O(M^2 \log M)$ on a Turing machine or RAM is not formalized in a machine model inside Lean.
2. **Strong NP-completeness of X3C and $\mathbf{P} \neq \mathbf{NP}$:** Concluding strong NP-hardness and non-existence of a deterministic polynomial-time algorithm (Corollaries 1–2) combines `checkedFullReductionTheorem` with the classical strong NP-completeness of Exact Cover by 3-Sets (Karp, 1972; Garey & Johnson, 1979, Problem [SP2]) under the assumption $\mathbf{P} \neq \mathbf{NP}$. Because $\mathsf{CNI\text{-}UT} \in \exists \mathbb{R} \subseteq \mathbf{PSPACE}$, an unconditional proof of $\mathsf{CNI\text{-}UT} \notin \mathbf{P}$ would separate $\mathbf{P}$ from $\mathbf{PSPACE}$.
3. **$\exists \mathbb{R} \subseteq \mathbf{PSPACE}$ membership (Proposition 1):** `checkedQuadraticPolynomialFormulation` certifies the exact algebraic equivalence between $\exists C \in \mathcal{C},\; U(C) \ge \tau$ and a finite disjunction over $i^* \in \mathrm{Fin}\, n$ of degree-$\le 2$ real polynomial inequality systems; general-instance attainment of $\max_{C \in \mathcal{C}} U(C)$ cites Saig et al. (2026, Theorem 5.3) and $\exists \mathbb{R} \subseteq \mathbf{PSPACE}$ cites Canny (1988). Neither external theorem is used in the hardness proof (Theorem 1 / Corollaries 1–2).
4. **Additional precision checks:**
   - In `checkedMainReductionValid`, `checkedMainCompleteness`, and `checkedMainSoundnessGap`, the hypothesis `1 ≤ I.q` is unused in the underlying lemmas (which hold for all `1 ≤ I.M`); `checkedFullReductionTheorem` removes all hypotheses and covers every `I : X3CInstance` uniformly.
   - Customer rewards `R k j` in `reduceX3C` are nonnegative and weakly increasing in the refined outcome $j$ for every coarse signal $k$ (matching the Lean specification `∀ k j j', j ≤ j' → J.R k j ≤ J.R k j'`); `R` is nonzero only at coarse signal `k = 0` (`sigReward`), which is permitted by `question.json` (which places no monotonicity requirement on `R` at all; moreover, because `q0` has identical rows, permuting coarse signals to place `sigReward` last would also preserve weak MLRP of `q0`).
   - Independent human peer review and priority confirmation remain pending.

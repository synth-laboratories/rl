# Formal-to-Informal Correspondence Audit · FRL-555

This review audits `Solution.lean` (`7,807` lines, `444,237` bytes, SHA-256 `9a138b6e9cf382a7dee9c59682f17c6bb2db5fd80e69e647cf3aa91297fbd138`) line-by-line against the frozen specification in `questions/FRL-555/v1/question.json` (SHA-256 `04cb353f2807742dad30a337f8711e0b58ce1197215b278f2ed8768e254b50ff`).

## Independent Replay and Hygiene Verdict

**PASS on replay, axioms, proof hygiene, and banned-token screening (exact replay match, zero diff); asset-size exception noted below.**

- **Replay command:** Read-only in-memory call to `publication.certificates.compile_file` invoking pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`) with flags `--trust=0 -M3600 -j2 -DwarningAsError=true`.
- **Exit status:** `exit_code = 0`, empty `stderr`, zero warnings, wall-clock duration `99.12 s` (default `maxHeartbeats = 200000`).
- **Receipt parity:** Exact diff `{}` against saved `verification.json` on all fields (`command`, `source_sha256`, `lean`, `binary_sha256_on_review_host`, `platform`, `mathlib`, `mathlib_manifest_sha256`, `package_revisions`, `date`, `exit_code`, `stdout`, `stderr`, `checks`, `axioms`).
- **Target ordering:** All 5 certified targets in `targets.json` match the 5 `example` / `#print axioms` declarations at lines 7797–7807 of `Solution.lean` in exact order.
- **Axioms:** Strictly `["propext", "Classical.choice", "Quot.sound"]` across all 5 certified targets.
- **Hygiene audit:**
  - `set_option autoImplicit false` (line 16); zero other `set_option` directives; only standard Mathlib imports (lines 1–14).
  - Token scan on proof body (lines 1–7796, line comments stripped): zero occurrences of `sorry`, `admit`, `unsafe`, `axiom`, `axioms`, `partial`, `extern`, `run_cmd`, `macro`, `elab`, `native_decide`, `implemented_by`, `csimp`, or `#`.
  - Block comments (`/-` or `-/`): **0** occurrences anywhere in `Solution.lean`.
  - `quality.boundary.BANNED` and `quality.boundary._scan_text`: **PASS** (zero banned matches, valid UTF-8, no control characters).
- **Asset size audit (caveat for publication gate):**
  - `Solution.lean` is **`444,237` bytes**, which exceeds the default `256,000`-byte (`250 KiB`) per-file asset cap enforced by `quality.boundary.check_content` (causing `check_content` to raise `Empty or oversized asset`).
  - The size reflects a completely self-contained, single-file formalization of the entire probability and RL stack (finite-prefix probability space, discrete Ville's inequality, self-normalized anytime martingale Bernstein inequality via MVT, Law of Total Variance, deterministic simplex and hypercube covers, backward DP domination, stationary count-splitting, self-bounding variance resolution, logarithmic inversion, and $H = 1$ edge case) with zero external helper modules.
  - Note that `quality/boundary.py` already accommodates certified standalone single-file proofs above `256,000` bytes via pinned size/digest allowances (e.g., `FRL-084` at `1,300,641` B, `FRL-202` at `762,612` B, `FRL-086` at `334,835` B, `FRL-318` at `327,323` B, `FRL-321` at `257,131` B). Downstream public integration would either add a pinned allowance for `FRL-555` or split the proof into modules if a strict 256 KB per-file cap is required.

---

## Line-by-Line Correspondence Against `question.json`

| Frozen clause (`question.json`) | Formal counterpart in `Solution.lean` | Audit verdict |
| --- | --- | --- |
| Episodic MDP with $S \ge 1$ states, $A \ge 1$ actions, horizon $H \ge 1$, fixed reset state $x_1$ | `S A H d : ℕ`, `1 ≤ S`, `hA : 1 ≤ A`, `hH : 1 ≤ H`, `1 ≤ d`, `x₁ : Fin S` universally quantified in `mainTheorem` (lines 7772–7785). | **Exact match.** Covers all edge cases ($H = 1$, $H = 2$, $S = A = d = 1$, $d \le S$, $d > S$). |
| Unknown stationary transition kernel shared across stages | `P : Fin S → Fin A → Fin S → ℝ`, `ValidKernel P` (`∀ s a, (∀ s', 0 ≤ P s a s') ∧ ∑ s', P s a s' = 1`, lines 405–406). In `mainTheorem`, `∃ alg : PrefFreeAlg S A H d` precedes `∀ {P}, ValidKernel P`. | **Exact match.** The algorithm `pfucbAlg` (lines 7496–7507) takes only `(hS, hA, hH, hd, x₁, r, hε0, hε1, hδ0, hδ1)` and never accesses `P`. |
| Known $d$ deterministic reward components $r_h(s, a) \in [0, 1]^d$ that can vary by stage | `r : Fin H → Fin S → Fin A → Fin d → ℝ`, `ValidReward r` (`∀ h s a i, 0 ≤ r h s a i ∧ r h s a i ≤ 1`, lines 408–409); `scalarReward` computes $\sum_i w_i r_h(s, a)_i$ (lines 429–431). | **Exact match.** Stage dependence is preserved throughout (`valNet` indexes over all `h : Fin (H - 1)` when `d ≤ S`, lines 3848–3855). |
| Collects $K$ complete episodes without knowing weights $w$; constructs rule $w \mapsto \pi(w)$ for all $w \in \Delta_d$ with no further interaction | `PrefFreeAlg S A H d` (lines 2498–2501) bundles `K : ℕ`, causal exploration `explore : (k : Fin K) → Pref S (k.1 * (H - 1)) → DetPolicy H S A`, and offline rule `rule : Pref S (K * (H - 1)) → (Fin d → ℝ) → DetPolicy H S A`. `algStepKernel` (lines 2558–2577) rolls out `explore` in `P` from `x₁` using only the $H - 1$ intra-episode transitions per episode. | **Exact match.** Strictly causal (episode $k$ sees only the prefix `Pref S (k.1 * (H - 1))`), strictly preference-free, and strictly non-interactive after episode $K$. |
| Nonnegative vector $w$ with unit $\ell_1$ norm | `InSimplex w` (`(∀ i, 0 ≤ w i) ∧ ∑ i : Fin d, w i = 1`, lines 411–412). | **Exact match.** |
| Policy can be randomized and stage-dependent; value at $x_1$ is expected sum of $w \cdot r_h(s_h, a_h)$ including deployment randomness | `ValidPolicy π` (`∀ h s, (∀ a, 0 ≤ π h s a) ∧ ∑ a, π h s a = 1`, lines 414–415); direct trajectory distribution `trajProb` (lines 730–734, normalized in `sum_trajProb_eq_one`, line 786) and expected return `trajValue` (lines 736–740) proved equal to backward Bellman recursion `bellmanV` (`trajValue_eq_bellmanV`, lines 888–1035). Output `DetPolicy` embeds into `ValidPolicy` via `detToRand` (lines 419–427). | **Exact match (strictly stronger).** Returning deterministic policies while certifying simultaneous $\varepsilon$-optimality against **both** `bellmanVStar` and **all** randomized stage-dependent policies `ValidPolicy` under `trajValue` is strictly stronger for an affirmative proof. |
| Target bound $K \le \widetilde{O}\!\left(\frac{\min\{d, S\} H^2 S A}{\varepsilon^2} + \frac{H^2 S^2 A}{\varepsilon}\right)$ hiding only logs in $S, A, d, H, 1/\varepsilon, 1/\delta$ | `explicitEpisodeBound S A H d ε δ` (lines 6857–6860): `(6e8 * min{d, S} * H^2 * S * A / ε^2 + 2e8 * H^2 * S^2 * A / ε) * (Real.log (10^4 * S * A * H * d / (ε * δ)))^2`. `mainTheorem` proves `1 ≤ alg.K ∧ (alg.K : ℝ) ≤ explicitEpisodeBound S A H d ε δ` for all $S, A, H, d \ge 1$ and $\varepsilon, \delta \in (0, 1)$. | **Exact match.** Hides strictly a quadratic logarithm $\ln^2(10^4 S A H d / (\varepsilon \delta))$ with explicit universal constants. |
| With probability $\ge 1 - \delta$ over data collection and rule construction, simultaneously within $\varepsilon$ of optimal at $x_1$ for every $w \in \Delta_d$, for all $\varepsilon, \delta \in (0, 1)$ | `probEvent (algStepKernel P x₁ alg.explore) (fun ω => ∀ w, InSimplex w → ...) ≥ 1 - δ` (lines 7779–7785), where `probEvent` sums `fullProb` over the finite sample space `Pref S (K * (H - 1))` (verified normalized in `sum_prefProb_eq_one`, line 1346, and `probEvent_nonneg`/`probEvent_le_one`, lines 1392–1413). | **Exact match.** Zero measurability gap (finite sample space) and zero excluded $(\varepsilon, \delta)$ or $(S, A, H, d)$ regimes. |

---

## Certified Targets (`targets.json`, exact order)

| # | Declaration (`FrontierRL.PrefFreeMORL555.Certificate`) | Mathematical content verified |
| --- | --- | --- |
| 1 | `checkedMdpModelAndLtv` (`mdpModelAndLtv`) | Exact equivalence `trajValue = bellmanV` for all randomized policies, optimal deterministic policy attainment & $H \|w - w'\|_1$ Lipschitzness of `bellmanVStar` (Lemma 1), and Law of Total Variance $\le H^2 / 4$ (Lemma 2). |
| 2 | `checkedConcentrationAndGrids` (`concentrationAndGrids`) | Deterministic simplex grid cardinality and $d/M$ rounding bound (Lemma 3), hypercube grid cardinality and $\zeta$ $\ell_\infty$-cover (Lemma 4), discrete-time Ville's inequality (Lemma 5), and anytime self-normalized martingale Bernstein inequality (Lemma 6). |
| 3 | `checkedDominationAndVariance` (`dominationAndVariance`) | Good event probability $\mathbb{P}(\mathcal{E}) \ge 1 - \delta$ (Lemmas 8–10), simultaneous optimism and $U$-domination for all $k$ and $w \in \Delta_d$ (Lemmas 11–12), and closed self-bounding variance resolution $\frac{1}{K}\sum_k U_0^k(x_1; w^k) \le P_\zeta + P_{\mathrm{lead}} + P_{\mathrm{low}}$ (Lemmas 13–16). |
| 4 | `checkedLogInversionAndSampleBound` (`logInversionAndSampleBound`) | Logarithmic inversion $\ln(37 M \ln^2 M) < 6 \ln M$ (Lemma 17), explicit episode bound `paramK ≤ explicitEpisodeBound`, and explicit error bounds $P_\zeta, P_{\mathrm{lead}}, P_{\mathrm{low}} \le \varepsilon / 6$. |
| 5 | `checkedMainTheorem` (`mainTheorem`) | Complete affirmative resolution of FRL-555 (`main_theorem_pref_free_morl`) for all $S, A, H, d \ge 1$ (both $H = 1$ and $H \ge 2$) and all $\varepsilon, \delta \in (0, 1)$, simultaneously against `bellmanVStar` and all randomized `ValidPolicy` under `trajValue`. |

---

## Remaining Bridge and Honest Scope Notes

- **Formal bridge for the frozen question:** **None.** Every clause of `FRL-555/v1/question.json`—stationary unknown kernel, stage-dependent known vector rewards in $[0, 1]^d$, fixed initial state $x_1$, causal preference-free exploration strictly independent of $P$, non-interactive rule construction, randomized stage-dependent deployment benchmark via exact trajectory returns, simultaneous $\varepsilon$-optimality over the entire continuous simplex $\Delta_d$ with probability $\ge 1 - \delta$, and explicit $\widetilde{O}\!\left(\frac{\min\{d, S\} H^2 S A}{\varepsilon^2} + \frac{H^2 S^2 A}{\varepsilon}\right)$ episode bound hiding only $\ln^2(10^4 S A H d / (\varepsilon \delta))$—is formally certified inside `Solution.lean` with standard axioms only.
- **Minor transparent implementation notes:**
  1. **Tie-breaking in `selectMaxW` and `selectMinK`:** While `argmaxFin` over `Fin A` uses explicit minimum-index recursion (lines 461–468), `selectMaxW` (line 3399) and `selectMinK` (line 7344) pick a maximizer over `Wfin` and a minimizer over `Fin K` using `Classical.choose` on `Finset.exists_max_image` / `Finset.exists_min_image`. Both are strictly deterministic functions of the observable empirical counts/prefix (zero dependence on $P$ or query $w$), and because both sets are finite and nonempty with standard linear orders, replacing `Classical.choose` with lexicographic tie-breaking changes nothing mathematically.
  2. **$H = 1$ convention:** `pfucbAlg` fixes $K = 1$ for $H = 1$ (collecting 1 episode with $K(H - 1) = 0$ intra-episode transitions and returning the exact greedy policy with $0$ suboptimality and probability $1 \ge 1 - \delta$), satisfying `1 ≤ alg.K` as well as `(alg.K : ℝ) ≤ explicitEpisodeBound`.
  3. **Asset size (`444,237` bytes):** Exceeds the default `256,000`-byte cap in `quality/boundary.py`, as documented in the Hygiene Verdict above.
  4. Independent human peer review and priority confirmation remain pending.

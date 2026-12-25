# Formal-to-Informal Correspondence and Scope Audit · FRL-428

This document records the exact formalization scope and clause-by-clause audit of `Solution.lean` (`9,521` lines, `587,807` bytes, SHA-256 `5c0a8a019fdd8867e505d4f3da66782d49f9008095a9a5cd0c55da58f5ea3980`) against the frozen specification `questions/FRL-428/v1/question.json` (SHA-256 `12194e7771e495c18134e981ffa265121957439024ca5dc3f06f0e78603197ba`).

*Human technical review is pending; no priority claim is made.*

---

## Independent Replay and Hygiene Verdict

**PASS (byte-for-byte replay parity with `verification.json`; hygiene and boundary checks clean; release size pin noted).**

- **Replay API:** Independent call to `publication.certificates.compile_file` and `publication.certificates.document` on `Solution.lean` and `targets.json`.
- **Toolchain & Libraries:** Pinned Lean 4.24.0 (`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and Mathlib (`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, manifest SHA-256 `d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8`), platform `macOS arm64`, binary SHA-256 `9544be237d91099efe1db8cb97d0c359fa13aa94f565e9972bfb8b63abbcb437`.
- **Command:** `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean` (elapsed `99.55 s`, `exit_code = 0`, `stderr = ""`).
- **Receipt parity:** `audit_replay.json` agrees **byte for byte** with `verification.json` across every field (`source_sha256`, `command`, `date`, `exit_code`, `stdout`, `stderr`, `checks`, `axioms`, and pinned revisions; `diff_keys = []`).
- **Target ordering:** All `4` declarations in `targets.json` match the `4` `example` / `#print axioms` checks at lines 9514–9521 of `Solution.lean` in exact source order.
- **Axioms:** Exclusively `["propext", "Classical.choice", "Quot.sound"]` across all `4` certified targets.
- **Hygiene & asset bounds:**
  - `set_option autoImplicit false` (line 12); zero other `set_option` directives (zero `maxHeartbeats` overrides).
  - Zero `/-` / `-/` block comments (`--` line comments only).
  - Zero occurrences of disallowed tokens (`sorry`, `admit`, `unsafe`, `axiom`, `partial`, `extern`, `macro`, `run_cmd`, `elab`, `native_decide`, `implemented_by`, `csimp`) outside comments; `#` occurs exclusively in the `4` terminal `#print axioms` directives.
  - Zero `_stage/*.olean` leftovers.
  - **Release pin note:** `Solution.lean` is `587,807` bytes (`> 256,000`-byte default asset cap), so public release requires pinning `(587807, "5c0a8a019fdd8867e505d4f3da66782d49f9008095a9a5cd0c55da58f5ea3980")` in `quality/boundary.py` (`ANTIGRAVITY2_PROOFS`).

---

## Clause-by-Clause Correspondence Against `question.json`

| Frozen clause (`question.json`) | Formal counterpart in `Solution.lean` | Audit verdict |
| --- | --- | --- |
| $K \ge 2$ arms, independent rewards $\mathcal{N}(\mu_i, 1)$, unknown $\mu \in \mathbb{R}^K$, known horizon $T \ge K$ | `Tape K T := (Fin K × Fin T) → ℝ`, `tapeMeasure K T μ := Measure.pi (fun p : Fin K × Fin T => gaussianReal (μ p.1) 1)` (lines 34–37; `gaussianReal m 1` has unit variance `1 : NNReal`). Quantified over all `K T : ℕ` with `2 ≤ K`, `K ≤ T`, and arbitrary `μ : Fin K → ℝ`. | **Exact match.** |
| Gaps $\Delta_i = \max_j \mu_j - \mu_i$ and expected regret $R_T(\mu) = \mathbb{E}[\sum_{t=1}^T \Delta_{A_t}]$ | `maxMean` (line 46), `gap` (line 49), `pathRegret` (line 496), and `regret` (line 500), proved equal to $\sum_i \Delta_i \mathbb{E}_\mu[N_i(T)]$ in `regret_eq_sum_gap_mul_expected_counts` (line 540). | **Exact match.** |
| True-index class: play each arm once, then maximize a deterministic Borel-measurable score depending only on arm label, $(K, T, t)$, and arm $i$'s own ordered observations/count, with fixed tie-breaking | `ArmScore K T` (line 225) requires `score : (i : Fin K) → (t : ℕ) → (s : ℕ) → (Fin s → ℝ) → ℝ` and `measurable_score`. `chooseArm` (line 239) plays `⟨t, h⟩` for `t < K` (`counts_init`, line 326) and `argmaxFin hK` (smallest `Fin K` index, `argmaxFin_ge` & `argmaxFin_tie_break`, lines 156–162) thereafter using 1-indexed round `t + 1` and `armObs ω i (c i)`. Zero dependence on other arms' observations or counts is enforced structurally by the type signature. | **Exact match.** |
| Worst-case regret $R_T^{\mathrm{wc}} := \sup_{\max_i \Delta_i \le 1} R_T(\mu) = O(\sqrt{KT})$ with universal constant | `worstCaseRegret` (line 504) takes `sSup` over all `μ : Fin K → ℝ` with `∀ i, gap hK μ i ≤ 1` (not restricted to $[0, 1]^K$). `minimaxOptimalitySpec` (line 9468) and `hybridPolicy_minimax` (line 9494) prove `worstCaseRegret ≤ 3120 * √(K * T)` for all `2 ≤ K ≤ T`; nonemptiness of the `sSup` set is witnessed by `μ = 0` in `worstCaseRegret_bound` (line 4189). | **Exact match.** |
| Uniform finite-time Sub-UCB $R_T(\mu) = O(\sum_{\Delta_i > 0}(\Delta_i + \frac{\log T}{\Delta_i}))$ with universal constant for every $K, T, \mu \in \mathbb{R}^K$ | `subUCBWeight` (line 80), `subUCBOptimalitySpec` (line 9473), and `hybridPolicy_subUCB` (line 9497) prove `regret ≤ 1100000000 * subUCBWeight` for all `2 ≤ K ≤ T` and all `μ : Fin K → ℝ` (including all-equal means, arbitrarily large/small gaps, and ties). | **Exact match.** |
| Exact asymptotic optimality $\lim_{T\to\infty} R_T(\mu)/\log T = \sum_{\Delta_i > 0} 2/\Delta_i$ for every fixed $K \ge 2$ and $\mu \in \mathbb{R}^K$, including ties among best arms | `asympConst` (line 84), `asymptoticOptimalitySpec` (line 9478), and `hybridPolicy_asymptotic` (line 9500) prove `Filter.Tendsto (fun T => regret (hybridScore K T) _ μ / Real.log T) atTop (nhds (asympConst _ μ))` for every `2 ≤ K` and every `μ : Fin K → ℝ` with no uniqueness assumption on optimal arms. | **Exact match.** |
| Single family of true-index policies obeying all three guarantees simultaneously | `simultaneousTriOptimalitySpec` (line 9483) existentially packages `policy : ∀ K T : ℕ, ArmScore K T` with universal `C₁, C₂ > 0` satisfying all three guarantees simultaneously, witnessed by `hybridScore`, `3120`, and `subC2 = 1100000000` in `hybridPolicy_simultaneous_tri_optimality` (line 9503). | **Exact match.** |

---

## Certified Targets (`targets.json`, Exact Source Order)

| # | Lean Declaration (`FrontierRL.FRL428.*`) | Target Spec (`FrontierRL.FRL428.*`) | Mathematical Content Verified |
| --- | --- | --- | --- |
| 1 | `hybridPolicy_minimax` | `minimaxOptimalitySpec` | Theorem 1(1): $\exists C_1 > 0$ (witnessed by $C_1 = 3120$) such that $R_T^{\mathrm{wc}} \le C_1\sqrt{KT}$ for all $2 \le K \le T$. |
| 2 | `hybridPolicy_subUCB` | `subUCBOptimalitySpec` | Theorem 1(2): $\exists C_2 > 0$ (witnessed by $C_2 = 1.1 \times 10^9$) such that $R_T(\mu) \le C_2 \sum_{\Delta_i > 0}(\Delta_i + \frac{\log T}{\Delta_i})$ for all $2 \le K \le T$ and $\mu \in \mathbb{R}^K$. |
| 3 | `hybridPolicy_asymptotic` | `asymptoticOptimalitySpec` | Theorem 1(3): $\lim_{T\to\infty} R_T(\mu)/\log T = \sum_{\Delta_i > 0} 2/\Delta_i$ for every fixed $K \ge 2$ and $\mu \in \mathbb{R}^K$, including arbitrary ties among optimal arms. |
| 4 | `hybridPolicy_simultaneous_tri_optimality` | `simultaneousTriOptimalitySpec` | Theorem 1 (combined): Existence of a single true-index policy family `policy : ∀ K T, ArmScore K T` and universal constants $C_1, C_2 > 0$ simultaneously satisfying Guarantees 1, 2, and 3. |

---

## Honest Scope Boundaries and Formalization Notes

1. **Pure true-index policy (meaning of "hybrid"):** Despite the identifier names `hybridScore` and `hybridPolicy`, the policy is strictly a **pure deterministic measurable true-index policy** (`hybridScore K T : ArmScore K T`). Its exploration function `fKT K T t s = gFun (psi * T / min(t, K * s))` (lines 29–30; proved equal to `max (gFun (psi * T / t)) (gFun (psi * T / (K * s)))` in `fKT_eq_max`, line 859) combines only the public round clock `t` and arm `i`'s own pull count `s`. It does not read any other arm's observations or pull counts, nor does it even use the arm label `_i : Fin K`.
2. **Unit-variance Gaussian scope (not general sub-Gaussian):** In exact agreement with `question.json`, rewards are modeled as independent $\mathcal{N}(\mu_i, 1)$ via `gaussianReal (μ p.1) 1`. While the upper bounds (minimax, Sub-UCB, and asymptotic upper bound) rely only on $1$-sub-Gaussian moment generating functions, the exact asymptotic lower bound $\sum_{\Delta_i > 0} 2/\Delta_i$ relies on the exact Gaussian KL divergence $\mathrm{KL}(\mathcal{N}(\mu_i, 1) \,\|\, \mathcal{N}(\mu'_i, 1)) = \frac{1}{2}(\mu_i - \mu'_i)^2$. Extensions to non-Gaussian or unknown-variance models are outside the scope of `Solution.lean`.
3. **Horizon-dependent family:** `hybridScore K T` depends explicitly on the known finite horizon `T`, exactly matching `question.json` ("The known horizon is $T \ge K$"). Horizon-free (anytime) tri-optimality is not claimed or proved.
4. **Universal constants are explicit but unoptimized:** The formalization witnesses $C_1 = 3120$ and $C_2 = 1{,}100{,}000{,}000$ (`subC2`). Both are strictly universal (independent of $K, T, \mu$), which satisfies the theoretical requirement of `question.json` verbatim, though no attempt was made to minimize numerical constants for empirical deployment.
5. **Canonical tape model and unreachable defensive branches:** Sequential bandit sampling is realized via the canonical product tape `Tape K T := (Fin K × Fin T) → ℝ`, which induces the exact same finite-horizon joint distribution of $(A_1, Y_1, \dots, A_T, Y_T)$ as adaptive Markov-kernel sampling. Because `counts S hK ω t i ≤ t` (`counts_le_t`, line 320), for every round `t < T` every accessed observation index satisfies `r.1 < counts ≤ t < T`, so the defensive `else 0` branches in `armObs` and `seqReward` are never reached during the $T$-round interaction.
6. **Edge cases:** All-equal means ($\Delta_i = 0$ for all $i$), multiple tied optimal arms, boundary horizons $T = K$, arbitrarily small gaps, and arbitrarily large gaps ($\Delta_i \gg 1$) are all handled explicitly without hidden assumptions.
7. **External review status:** Human technical review is pending; no priority claim is made.

# Formal Correspondence and Scope Audit — FRL-443 (Revision 1)

## Audit Verdict

**PASS — Exact end-to-end formal correspondence; zero remaining prose bridge for FRL-443 v1.**

Every mathematical object, hypothesis, sign, index, and quantifier in the frozen specification of FRL-443 v1 (`question.json`, SHA-256 `77bab53488abf677068ed23307cd8367285b31d854596665f29fcc7d375766e6`) is faithfully encoded in [Solution.lean](../Solution.lean), and the Lean 4.24.0 kernel independently replayed all 8 targets in [targets.json](../targets.json) with zero errors, zero warnings, zero unapproved axioms, and byte-identical output to [verification.json](../verification.json).

---

## Independent Replay Verification (2026-12-23)

An independent read-only in-memory replay of `publication.certificates.compile_file` against [Solution.lean](../Solution.lean) and [targets.json](../targets.json) confirmed:

- **Command:** `lean --trust=0 -M3600 -j2 -DwarningAsError=true Solution.lean`
- **Lean commit:** `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` (macOS arm64; binary SHA-256 `9544be237d91099efe1db8cb97d0c359fa13aa94f565e9972bfb8b63abbcb437`)
- **Mathlib commit:** `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` (manifest SHA-256 `d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8`)
- **Source size & digest:** `79,868` bytes (`1,762` lines, strictly below the `256,000`-byte asset limit), SHA-256 `8ae71c54bbd5fac063fa876e6cfaf844035aae806080e8208c88f50c0f60aa98`
- **Exit code & stderr:** `exit_code = 0`, `stderr = ""`
- **Exact diff against saved `verification.json`:** `{}` (empty diff across all fields, including `stdout`, `checks`, `axioms`, and package revisions)
- **Targets & order:** All 8 declarations in `FrontierRL.RegularizedPI443.Certificate` match [targets.json](../targets.json) in exact order
- **Axioms:** Every target depends strictly on `["propext", "Classical.choice", "Quot.sound"]`
- **Hygiene & boundary checks:** `set_option autoImplicit false` (line 13); only standard Mathlib imports (lines 1–11); zero occurrences of `sorry`, `admit`, `unsafe`, `axiom`, `axioms`, `partial`, `extern`, `run_cmd`, `macro`, `elab`, `native_decide`, `implemented_by`, `#`, or block comments `/-` in the proof body; passes `quality.boundary.check_content` with zero banned-pattern hits.

---

## Line-by-Line Definition Audit (`Solution.lean` vs. Frozen `question.json`)

| Frozen element (`FRL-443/v1/question.json`) | Lean declaration & lines | Audit check |
| --- | --- | --- |
| Finite discounted MDP with common finite action set $A$, kernel $P$, expected rewards $\|r(s,a)\| \le R$, $\gamma \in (0, 1)$ | `FiniteMDP S A` ([L21–L29](../Solution.lean#L21-L29)) | **Exact.** Requires `[Fintype S] [Fintype A] [Nonempty S] [Nonempty A]`, `0 ≤ P s a s'`, `∑ s', P s a s' = 1`, `\|r s a\| ≤ R`, `0 < γ`, `γ < 1`. No hidden ergodicity or irreducibility assumption. |
| Strictly positive stochastic policies along the softmax trajectory | `PosPolicy S A` ([L31–L34](../Solution.lean#L31-L34)) | **Exact invariant.** Uniform $\pi_0$ is strictly positive (`uniformPolicy`, [L79–L87](../Solution.lean#L79-L87)) and every finite softmax step preserves strict positivity (`softmaxUpdate`, [L102–L108](../Solution.lean#L102-L108)). Does *not* restrict $q^*$ (which maximizes over all $a' \in A$). |
| Sup norm $\|\cdot\|_\infty$ | `infNorm` ([L36–L38](../Solution.lean#L36-L38)) | **Exact.** `Finset.univ.sup' Finset.univ_nonempty (fun p : S × A => \|q p.1 p.2\|)`, equal to $\max_{(s,a) \in S \times A} \|q(s,a)\|$. |
| Uniform $\pi_0(a \mid s) = 1 / \|A\|$ | `uniformPolicy` ([L79–L87](../Solution.lean#L79-L87)) | **Exact.** Constant `1 / (Fintype.card A : ℝ)` with proved positivity and unit row sum. |
| Softmax step $\pi_{j+1}(a \mid s) \propto \pi_j(a \mid s)\exp(q_j(s,a)/\lambda)$ | `softmaxDen`, `softmaxUpdate` ([L89–L108](../Solution.lean#L89-L108)) | **Exact.** Natural exponential `Real.exp (q s a / lam)`, normalized statewise by `∑ a, π.prob s a * Real.exp (q s a / lam) > 0`. |
| Statewise expectation $E_\pi q$ and KL divergence $\mathrm{KL}(\pi \| \mu)$ | `expectedQ`, `klDiv` ([L110–L116](../Solution.lean#L110-L116)) | **Exact.** `klDiv π μ s = ∑ a, π.prob s a * Real.log (π.prob s a / μ.prob s a)` uses natural `Real.log` and the exact direction $\mathrm{KL}(\pi \| \mu) \ge 0$ (`klDiv_nonneg`, [L749–L772](../Solution.lean#L749-L772)). |
| Operator $T^\lambda_{\pi \mid \mu} q = r + \gamma P(E_\pi q - \lambda\,\mathrm{KL}(\pi \| \mu))$ | `bellmanKL` ([L118–L121](../Solution.lean#L118-L121)) | **Exact.** Both expectation and KL penalty are evaluated at successor state $s'$, weighted by $P(s' \mid s, a)$, scaled by $\gamma$, and added to $r(s, a)$ with the exact minus sign before $\lambda\,\mathrm{KL}(\pi \| \mu)$. |
| Multi-step recursion $q_{j+1} = (T^\lambda_{\pi_{j+1} \mid \pi_j})^m q_j + \varepsilon_{j+1}$ | `regPI` ([L123–L130](../Solution.lean#L123-L130)) | **Exact.** Base `(uniformPolicy S A, q₀)` at `0`; step `j + 1` computes `π_next = softmaxUpdate lam π_j q_j` and applies `(bellmanKL M lam π_next π_j)^[m]` (holding both `π_next` and `π_j` fixed across all $m$ compositions) to `q_j`, then adds `ε (j + 1)`. |
| Complexity constant $B_\lambda = (R + \lambda\log\|A\|)/(1-\gamma)$ | `B_lam` ([L132–L134](../Solution.lean#L132-L134)) | **Exact.** Natural `Real.log (Fintype.card A : ℝ)`. |
| Unregularized action values $q^\pi$ and $q^*$ | `bellmanEval`, `bellmanOpt`, `qPi`, `qStar` ([L138–L300](../Solution.lean#L138-L300)) | **Exact.** Both operators are proved `ContractingWith ⟨M.γ, M.γ_pos.le⟩` on `S → A → ℝ`; `qPi` and `qStar` are defined as their unique Banach fixed points (`qPi_isFixedPt`, `qPi_unique`, `qStar_isFixedPt`, `qStar_unique`). Note `bellmanOpt` maximizes over all `a' : A` via `Finset.univ.sup'`, matching unregularized optimal control over all (including deterministic) policies. |
| Admissibility $\|q_j\|_\infty \le R / (1 - \gamma)$ for $0 \le j \le k$ | `AdmissibleTrajectory` ([L313–L316](../Solution.lean#L313-L316)) | **Exact.** Quantifies `∀ j ≤ k`, covering `j = 0` (`q₀`) through `j = k` (`q_k`). On the witness, `traj_strictly_admissible` ([L1294–L1335](../Solution.lean#L1294-L1335)) proves the strict bound `< 10` for all `j : ℕ`. |
| Claimed inequality $(\star)$ | `SignedErrorBound` ([L318–L324](../Solution.lean#L318-L324)) | **Exact.** Evaluates `qStar M - qPi M (regPI ... k).1` on the left, sums `ε j` over `Finset.Icc 1 k` *before* taking `infNorm` on the right, divides by `k : ℝ`, adds `B_lam M lam / (k : ℝ)`, and scales by `C_m / (1 - M.γ)`. |
| Universal negation for every fixed $m \ge 2$ | `frl_443_disproof_general` ([L1638–L1651](../Solution.lean#L1638-L1651)) / `checkedDisproofGeneral` ([L1731–L1741](../Solution.lean#L1731-L1741)) | **Exact.** Proves `∀ m : ℕ, 2 ≤ m → ¬ ∃ C_m : ℝ, ∀ (S A : Type) ... (M : FiniteMDP S A) (lam : ℝ), 0 < lam → ∀ k ≥ 1, ∀ q₀ ε, AdmissibleTrajectory M lam m q₀ ε k → SignedErrorBound M lam C_m m q₀ ε k`. Handles both $C_m \le 0$ and $C_m > 0$ (`frl_443_disproof_witness`, [L1579–L1636](../Solution.lean#L1579-L1636)). |

---

## Certified Declarations (`FrontierRL.RegularizedPI443.Certificate`)

All 8 checks live in [Solution.lean (L1653–L1762)](../Solution.lean#L1653-L1762):

| Check | Mathematical content certified |
| --- | --- |
| `checkedBellmanFixedPoints` | For every finite discounted MDP `M`, `qPi M π` and `qStar M` are the unique fixed points of the unregularized Bellman evaluation and optimality operators. |
| `checkedCounterInstance` | Defines `counterMDP` on `Fin 4 × Fin 2` with `R = 1 = infNorm counterMDP.r`, `γ = 9/10 ∈ (0,1)`, exact closed forms `qStar counterMDP = counterQStar`, `qPi counterMDP π = counterQPi π`, and `infNorm (qStar - qPi π) = (9/10) * (1 - π.prob s0 a0)`. |
| `checkedElementaryBounds` | Exact KL identities `dOdd = tanh1 - Lconst`, `dEven = Lconst`, `dOdd + dEven = tanh1` and strict rational brackets `log 2 < 1`, `3/4 < tanh1 < 4/5`, `2/5 < Lconst < 1/2`, `1/4 < dOdd < 2/5 < dEven < 1/2` derived from 5-term Taylor bounds on `Real.exp 1`. |
| `checkedTrajectoryAndAdmissibility` | Full 7-part inductive trajectory characterization `TrajInvariant m k` for all `m ≥ 2` and all `k : ℕ`, plus strict admissibility `infNorm (counterTraj m j).2 < R/(1-γ)` for every `j : ℕ`. |
| `checkedZeroSignedAverage` | Exact signed cancellation `∑ j ∈ Finset.Icc 1 (2 * n), counterEps j s a = 0` for all `n : ℕ` and all `(s, a)`. |
| `checkedPersistentNegativeDrift` | Exact telescoping sum for `vSeq`, uniform slope bound `alpha m / (1 - γ0^m) ≥ 90/19`, log-odds bound `log (π_{2n}(a_0|s_0) / π_{2n}(a_1|s_0)) < -(3/2) n + 28` for all `m ≥ 2, n ≥ 1`, and suboptimality `infNorm (qStar - qPi π_{2n}) > 9/20` for all `n ≥ 19`. |
| `checkedDisproofWitness` | For every `m ≥ 2` and `C_m : ℝ`, exhibits `k = 2n ≥ 38` on the single fixed instance `(counterMDP, λ = 1, q₀ = 0, counterEps)` with strict violation `LHS > RHS`. |
| `checkedDisproofGeneral` | Negated universal statement matching `FRL-443` v1 verbatim for every `m ≥ 2`. |

---

## Remaining Prose Bridge and Honest Caveats

- **Remaining prose bridge for FRL-443 v1:** **None.** The Lean theorem `checkedDisproofGeneral` directly refutes the exact frozen claim of FRL-443 v1 without any unformalized reduction, hand-checked arithmetic, or prose glue.
- **Universe choice (`Type`):** `disproofGeneral` quantifies over `S A : Type` (universe `0`), which contains `Fin n` for every finite cardinality $n$ and therefore represents every finite MDP up to bijection.
- **Structure of the counterexample MDP:** `counterMDP` is a deterministic, reducible four-state chain with two absorbing states (`s_1, s_2`). The frozen question assumes only a finite discounted MDP with common finite action set $A$ and imposes no ergodicity or irreducibility condition.
- **Algorithmic scope:** The disproof concerns the exact KL-regularized multi-step evaluation operator $(T^\lambda_{\pi_{j+1} \mid \pi_j})^m$ ($m \ge 2$) under arbitrary admissible signed errors $\varepsilon_j$. It does not contradict Vieillard et al.'s $m = 1$ theorem, nor does it apply to ordinary unregularized Bellman evaluation (where the KL penalty is omitted from the evaluation operator) or to trajectories where $\|\varepsilon_j\|_\infty \to 0$.
- **Boundary between certificate and supplementary prose:** Section 6 of [manuscript.md](../manuscript.md) and Questions 3–5 of [exercise.md](../exercise.md) (the exact $m = 1$ positive baseline calculation, the critical discount threshold $\gamma_*(2) \approx 0.8276$, the 1-state bandit necessity remark, the 2-state self-loop variant, and the $\eta$-teleportation ergodic perturbation check) are explanatory context outside the Lean certificate. Independent peer review and research priority remain pending.

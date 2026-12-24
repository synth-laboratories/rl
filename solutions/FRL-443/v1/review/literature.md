# Independent Literature and Novelty Audit — FRL-443 (Revision 1)

**Audit date:** 2026-12-23
**Question audited:** `FRL-443` v1 — *"Can regularized policy iteration preserve signed error cancellation after multiple evaluation steps?"*
**Novelty verdict:** **No matching prior resolution (positive or negative) located as of 2026-12-23.** Independent human peer review and priority confirmation remain pending.

---

## 1. Parent Paper and Author Follow-Ups

1. **Vieillard, Kozuno, Scherrer, Pietquin, Munos, and Geist (2020/2021)** — *Leverage the Average: an Analysis of KL Regularization in Reinforcement Learning*, NeurIPS 2020; [arXiv:2003.14089v1](https://arxiv.org/pdf/2003.14089v1#page=3) (31 Mar 2020) and latest version [arXiv:2003.14089v5](https://arxiv.org/pdf/2003.14089v5#page=4) (6 Jan 2021).
   - **Closest theorem:** Section 4, Theorem 1 and the following sup-norm corollary (v5, p. 4) prove that for **$m = 1$** in the KL-only scheme ($\tau = 0, \lambda > 0$), $\|q^* - q^{\pi_k}\|_\infty \le \frac{2}{1-\gamma}\bigl\|\frac{1}{k}\sum_{j=1}^k \varepsilon_j\bigr\|_\infty + \frac{4 B_\lambda}{(1-\gamma)k}$.
   - **Exact mismatch:** Restricted strictly to $m = 1$ (one-step regularized AVI / MDVI). In Section 4, extending the signed-error averaging analysis to general $m > 1$ (Approximate Modified Policy Iteration with multiple evaluation steps) is explicitly left open. No arXiv revision newer than v5 (`2021-01-06`) was found.

2. **Vieillard (PhD dissertation, Université de Lille / Inria)** — *Apprenticeship Learning: transferring human motivations to artificial agents*.
   - **Closest content:** Incorporates the NeurIPS 2020 *Leverage the Average* $m = 1$ KL-regularization analysis and related regularized RL chapters.
   - **Exact mismatch / coverage note:** Indexed summaries and repository metadata show the $m = 1$ error-averaging theory rather than a resolution (or counterexample) for $m \ge 2$ signed error cancellation; direct full-text PDF inspection of the dissertation was not available in this environment and is recorded as a coverage gap below.

3. **Vieillard, Scherrer, Pietquin, and Geist (2020)** — *Momentum in Reinforcement Learning*, AISTATS 2020 ([arXiv:2003.00568](https://arxiv.org/abs/2003.00568)).
   - **Exact mismatch:** Introduces Momentum Value Iteration (MoVI) averaging value iterates in a 1-step VI scheme; does not address $m$-step KL-regularized evaluation $(T^\lambda_{\pi_{j+1} \mid \pi_j})^m$ for $m \ge 2$.

4. **Kozuno, Yang, Vieillard, Kitamura, Tang, Mei, Ménard, Azar, Valko, Munos, Pietquin, Geist, and Szepesvári (2022)** — *KL-Entropy-Regularized RL with a Generative Model is Minimax Optimal*, [arXiv:2205.14211](https://arxiv.org/abs/2205.14211).
   - **Closest content:** Establishes minimax-optimal sample complexity for sample-based Mirror Descent Value Iteration (MDVI) with KL and entropy regularization under a generative model.
   - **Exact mismatch:** Analyzes 1-step MDVI ($m = 1$ Bellman evaluation step per policy update); its integer parameter $M$ denotes the number of next-state generative samples drawn per state-action pair, not the number of inner Bellman evaluation iterations $m$, and it assumes stochastic sampling errors rather than arbitrary signed errors under $(T^\lambda_{\pi_{j+1} \mid \pi_j})^m$ ($m \ge 2$).

---

## 2. Closely Related Positive Bounds (2019–2026) and Exact Mismatches

| Paper | Closest theorem / result | Exact assumption, operator, or quantifier mismatch vs. FRL-443 v1 |
| --- | --- | --- |
| **Geist, Scherrer, Pietquin (2019)**, *A Theory of Regularized Markov Decision Processes*, ICML 2019, PMLR 97 ([PDF, p. 7](https://proceedings.mlr.press/v97/geist19a/geist19a.pdf#page=7)) | Mirror-Descent Modified Policy Iteration (MD-MPI), Corollaries 2–3 & Proposition 4 | Bounds *cumulative* policy loss (controlling the best policy seen / average regret) in exact or norm-accumulating regimes; does **not** give a last-iterate signed-error-average bound $\bigl\|\frac{1}{k}\sum_{j=1}^k \varepsilon_j\bigr\|_\infty$ for $m \ge 2$. |
| **Kozuno, Uchibe, Doya (2019)**, *Theoretical Analysis of Efficiency and Robustness of Softmax and Gap-Increasing Operators in RL*, AISTATS 2019, PMLR 89 ([PMLR](https://proceedings.mlr.press/v89/kozuno19a.html)) | Conservative Value Iteration (CVI) error-propagation bounds | One-step value-iteration ($m = 1$) operator analysis; does not cover multi-step KL-regularized evaluation $(T^\lambda_{\pi_{j+1} \mid \pi_j})^m$ with $m \ge 2$. |
| **Abbasi-Yadkori et al. (2019)**, *POLITEX: Regret Bounds for Policy Iteration using Expert Prediction*, ICML 2019 ([PMLR](https://proceedings.mlr.press/v97/abbasi-yadkori19a.html)) | Cumulative/average-policy regret with summed $Q$-estimates | Uses *unregularized* policy evaluation ($\hat{q}_j = q^{\pi_j} + \varepsilon_j$, no $-\lambda\,\mathrm{KL}(\pi_{j+1} \| \pi_j)$ inside the evaluation operator) and bounds average regret across iterations rather than last-iterate error under $m$-step KL-regularized backups. |
| **Kitamura, Zhu, Matsubara (2021)**, *Geometric Value Iteration: Dynamic Error-Aware KL Regularization for RL*, ACML 2021, PMLR 157 ([PDF, p. 5](https://proceedings.mlr.press/v157/kitamura21a/kitamura21a.pdf#page=5)) | Theorem 2 (weighted signed-error sum under time-varying KL weights $\lambda_j$) | Strictly restricted to the one-step ($m = 1$) evaluation scheme; multi-step $m \ge 2$ evaluation remains outside Theorem 2. |
| **Tomar, Shani, Efroni, Ghavamzadeh (2020/2022)**, *Mirror Descent Policy Optimization*, [arXiv:2005.09814](https://arxiv.org/abs/2005.09814) | MDPO convergence analysis | Evaluates *unregularized* (or fixed-entropy) policy values; does not iterate the relative-KL evaluation operator $(T^\lambda_{\pi_{j+1} \mid \pi_j})^m$ or claim signed-error cancellation across $m \ge 2$ steps. |
| **Zhan, Cen, Huang, Chen, Lee, Chi (2021/2023)**, *Policy Mirror Descent for Regularized RL*, SIAM J. Optim. 33(2) ([arXiv:2105.11066](https://arxiv.org/abs/2105.11066)); **Lan (2022/2023)**, *Policy Mirror Descent for RL*, Math. Program. ([arXiv:2102.00135](https://arxiv.org/abs/2102.00135)) | Linear convergence of GPMD / PMD under exact and inexact evaluation | Evaluates fixed-regularizer (e.g., entropy) or unregularized $Q^{\pi_j}$, not the step-to-step relative-KL operator $(T^\lambda_{\pi_{j+1} \mid \pi_j})^m$; inexactness enters via uniform error norms $\max_j \|\varepsilon_j\|_\infty$ with no signed cancellation. |
| **Protopapas and Barakat (2024)**, *Policy Mirror Descent with Lookahead* ($h$-PMD), NeurIPS 2024 ([arXiv:2403.14156](https://arxiv.org/abs/2403.14156)) | $\gamma^h$-linear convergence and generative-model sample complexity | Multi-step depth $h$ is $h$-step *greedy lookahead* in policy improvement, not $m$-step KL-regularized policy evaluation $(T^\lambda_{\pi_{j+1} \mid \pi_j})^m$; errors are norm-bounded / stochastic, not arbitrary signed errors. |
| **Davey, Shilova, Driss, Akrour (2025)**, *StaQ: a Finite Memory Approach to Discrete Action Policy Mirror Descent*, [arXiv:2506.13862](https://arxiv.org/abs/2506.13862) | Finite-memory PMD retaining the last $M$ $Q$-functions with error averaging | The parameter $M$ is a *sliding-window memory length* in the actor sum over past $Q$-functions, while evaluation uses 1-step entropy-regularized VI ($q_{k+1} = \mathcal{T}^{\pi_{k+1}}_{\tau_{k+1}} q_k + \varepsilon_{k+1}$) or full fixed-entropy evaluation ($q_k = Q^{\pi_k}_\tau + \varepsilon_k$) — **not** $m \ge 2$ compositions of the relative-KL evaluation operator $T^\lambda_{\pi_{j+1} \mid \pi_j}$. |
| **Liu, Li, Wei (2025)**, *On the Convergence of Policy Mirror Descent with Temporal Difference Evaluation*, [arXiv:2509.18822v1](https://arxiv.org/pdf/2509.18822v1#page=9) (23 Sep 2025) | Theorem 3.6 & Remark 3.4 (p. 9); Algorithm 3 & Theorem G.5 (p. 40); Theorem G.15 (p. 46) | Uses *ordinary, unregularized* TD / $\mathrm{TD}(n)$ Bellman evaluation (no $-\lambda\,\mathrm{KL}(\pi_{j+1} \| \pi_j)$ inside the evaluation operator). Its last-policy $O(1/T)$ bounds assume exact evaluation, while its inexact adaptive-rate theorem (Theorem G.15) assumes uniform error norms with a quadratic horizon factor $(1-\gamma)^{-2}$ and no signed cancellation. |

---

## 3. Closest Negative / Counterexample Results

1. **Lazić, Hao, Abbasi-Yadkori, Schuurmans, and Szepesvári (2021)** — *Optimization Issues in KL-Constrained Approximate Policy Iteration*, [arXiv:2102.06234](https://arxiv.org/abs/2102.06234).
   - **Closest result:** Constructs explicit cycling / non-convergence counterexamples with linear expected regret for *hard KL-constrained* approximate policy iteration ($\mathrm{KL}(\pi \| \pi_j) \le \delta$ trust-region constraint), even in simple tabular/bandit settings with exact subproblem solves.
   - **Exact mismatch:** Targets *hard KL constraints*, explicitly contrasting them with *KL regularization* (which they analyze as smoothing the optimization landscape). It does not study multi-step KL-regularized Bellman evaluation $(T^\lambda_{\pi_{j+1} \mid \pi_j})^m$ ($m \ge 2$) or signed error cancellation.

2. **Public automated-proof and formal-proof registries:** Searches across indexed public records for Hexagon, We-Solve, MathAudit, FrontierRL, and Lean 4 formalizations (`"FRL-443"`, `"RegularizedPI443"`, `"Leverage the Average"`, `"KL-regularized policy iteration"`) found no prior published resolution or formalization of FRL-443 as of 2026-12-23.

---

## 4. Search Log (43 Web Queries Executed on 2026-12-23)

1. `"Leverage the Average" "2003.14089" Vieillard "m > 1" OR "modified policy iteration" OR "multiple" evaluation steps`
2. `"Nino Vieillard" thesis OR PhD "Leverage the Average" OR "KL regularization" "error" averaging`
3. `"Leverage the Average: an Analysis of KL Regularization" citing OR "extends" OR "open question" OR "counterexample"`
4. `"KL-regularized" "modified policy iteration" "error" averaging OR cancellation OR "sum of errors"`
5. `"Kitamura" "Geometric Value Iteration" OR "Matsubara" "KL" "modified policy iteration" OR "multi-step" error averaging`
6. `"2509.18822" OR "Policy Mirror Descent with Temporal Difference Evaluation" "Vieillard" OR "error cancellation" OR "KL"`
7. `"Leverage the Average" "2003.14089" "Section 4" OR "multiple" "evaluation" "open" OR "future work" OR "m > 1"`
8. `"Apprenticeship Learning: transferring human motivations" "Vieillard" "m > 1" OR "modified policy iteration" OR "Leverage the Average"`
9. `"Mirror Descent Modified Policy Iteration" "error" OR "sum of errors" OR "counterexample" OR "averaging"`
10. `"MD-MPI" OR "MDVI" "KL" "modified policy iteration" "error propagation" "Vieillard" OR "Geist" OR "Scherrer"`
11. `"Kozuno" "KL" "error" averaging OR cancellation "modified policy iteration" OR "value iteration" 2021..2026`
12. `"Politex" OR "Abbasi-Yadkori" "KL" "modified policy iteration" "m" steps "error" averaging OR cancellation`
13. `"2205.14211" OR "KL-Entropy-Regularized RL with a Generative Model" "Kozuno" "m" OR "modified policy iteration" OR "averaging"`
14. `"Mirror Descent Policy Optimization" Tomar "modified policy iteration" OR "m > 1" OR "error averaging" OR "Vieillard"`
15. `"Leverage the Average" "open" OR "left for future" OR "m = 1" OR "m > 1" OR "general m" Vieillard`
16. `"counterexample" ("KL-regularized" OR "regularized policy iteration" OR "policy mirror descent" OR "MD-MPI") ("error" OR "diverges" OR "fails" OR "suboptimal")`
17. `"policy mirror descent" "multi-step" OR "m-step" "inexact" OR "error" "average" OR "cancellation" 2021..2026`
18. `"Shani" "Efroni" "Mannor" OR "Lan" "Xiao" "Policy Mirror Descent" "KL" "modified policy iteration" "sum of errors"`
19. `"StaQ" "EPMD" OR "finite-memory" "Policy Mirror Descent" error averaging OR cancellation`
20. `"h-PMD" "Policy Mirror Descent" multi-step lookahead arXiv`
21. `"Optimization Issues in KL-Constrained Approximate Policy Iteration" Lazic arXiv OR ICML`
22. `"2003.14089" "exact" OR "multiple" "evaluation" "open" OR "m > 1" OR "m = 1" site:arxiv.org`
23. `"Nino Vieillard" "TEL" OR "theses.fr" OR "hal.science" "Leverage the Average" OR "KL regularization"`
24. `"KL-regularized" "policy iteration" "counterexample" OR "fails" OR "does not hold" "m" steps OR "error averaging"`
25. `"FRL-443" OR "RegularizedPI443" OR ("Vieillard" "signed error cancellation" "regularized policy iteration")`
26. `("Hexagon" OR "We-Solve" OR "MathAudit" OR "Lean 4") ("Leverage the Average" OR "KL-regularized policy iteration" OR "Vieillard")`
27. `"Zhan" "Cen" "Huang" "Chen" "Lee" "Chi" "Policy Mirror Descent for Regularized Reinforcement Learning" "modified policy iteration" OR "error averaging"`
28. `"Toshinori Kitamura" OR "Lingwei Zhu" "KL" "modified policy iteration" OR "error cancellation" OR "error averaging" 2022..2026`
29. `"Matthieu Geist" OR "Bruno Scherrer" "KL regularization" "modified policy iteration" OR "m > 1" OR "error propagation" 2021..2026`
30. `"StaQ: a Finite Memory Approach" arXiv "error" "m" OR "modified policy iteration" OR "Vieillard"`
31. `"StaQ: a Finite Memory Approach to Discrete Action Policy Mirror Descent" arXiv ID year equation "Q_k" OR "Bellman"`
32. `"Kozuno" "2019" "Theoretical Analysis of Efficiency and Robustness of Softmax" "error" averaging OR KL`
33. `"Momentum in Reinforcement Learning" Vieillard "m > 1" OR "modified policy iteration" OR "error" averaging`
34. `"T^" "KL" "modified policy iteration" "m >= 2" OR "m > 1" "Vieillard" OR "Geist" "error"`
35. `"Leverage the Average" "2024" OR "2025" OR "2026" arXiv "error" "policy iteration" OR "modified policy iteration"`
36. `"Policy Mirror Descent" "error cancellation" OR "signed error" OR "norm of the average" 2020..2026 arXiv`
37. `"2506.13862" "StaQ" "Theorem" OR "KL" OR "entropy" OR "modified policy iteration" OR "m" steps site:arxiv.org`
38. `"2003.14089" "v5" OR "v6" OR "v7" site:arxiv.org`
39. `"2509.18822" "v1" OR "v2" OR "v3" site:arxiv.org`
40. `"2205.14211" "MDVI" OR "modified policy iteration" OR "m = 1" OR "m > 1" site:arxiv.org`
41. `"2506.13862" "policy evaluation" OR "unregularized" OR "q_k" OR "regularized Bellman" "StaQ"`
42. `"Leverage the Average" "for m = 1" OR "m > 1" OR "modified policy iteration" "future" OR "open" OR "generalize" OR "extend"`
43. `"Guanghui Lan" "Policy Mirror Descent" "inexact" OR "error" "sum" OR "average" OR "m-step"`

*(All 43 web search queries above were executed on 2026-12-23.)*

---

## 5. Limitations and Coverage Gaps

- **Indexed-text inspection:** For several 2022–2026 preprints (notably `arXiv:2205.14211`, `arXiv:2403.14156`, `arXiv:2506.13862`, and `arXiv:2509.18822`) and for Nino Vieillard's PhD dissertation, this audit relied on web-search summaries and indexed excerpts rather than downloading and inspecting every appendix page directly.
- **Unindexed or private work:** Recent workshop papers, late-2026 preprints not yet indexed, personal lecture notes, or unpublished remarks could escape web search.
- **Disposition:** No matching prior resolution of `FRL-443` v1 was located as of 2026-12-23; independent human technical review and priority confirmation remain outstanding.

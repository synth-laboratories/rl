# Prior work and novelty review — FRL-480 v1

**Review date:** 2026-12-22
**Question:** [FRL-480 v1](../../../../FrontierRL-public/questions/FRL-480/v1/question.json) — *Can bigger buffers and batches make fixed-step linear TD arbitrarily accurate?*
**Verdict:** **No prior resolution matching FRL-480 v1 located as of 2026-12-22.**

An adversarial literature search across the parent paper and its revisions, all subsequent 2024–2026 papers by the parent authors, citing and adjacent literature on linear temporal-difference (TD) learning, Markovian linear stochastic approximation (LSA), experience replay, reverse experience replay, multiscale replay, and publicly indexed AI/formal-proof repositories found no existing theorem establishing the frozen constant-step, unprojected, last-iterate bound for on-policy linear TD(0) with continuously refreshed overlapping FIFO experience replay and simultaneous uniform-with-replacement minibatch updates. Moreover, our proof establishes the strictly sharper parametric rate $B^{-1/2} + L^{-1/2}$ (improving on the $B^{-1/4} + L^{-1/4}$ benchmark inherited from Lim and Lee's tabular theorem) uniformly for all $L \ge 1$.

A missing search hit cannot guarantee priority. Recent unindexed preprints, workshop notes, theses, or private work can escape web indexing. Independent priority confirmation and human peer review remain outstanding.

---

## 1. Parent source and author follow-ups

### Parent paper

- **Han-Dong Lim & Donghwan Lee**, *Finite-Time Analysis of Temporal Difference Learning with Experience Replay*, TMLR 2024 (OpenReview forum [`DwgRm72GQF`](https://openreview.net/forum?id=DwgRm72GQF), accepted August 2024); initial preprint [`arXiv:2306.09746v1`](https://arxiv.org/pdf/2306.09746v1) (16 June 2023) and revised preprint [`arXiv:2306.09746v2`](https://arxiv.org/pdf/2306.09746v2) (15 April 2025).
- **Closest theorem:** Theorem 3.6(1), eq. (15), pp. 10–11 of `2306.09746v2`. For **tabular** on-policy TD(0) under a stationary irreducible aperiodic chain with bounded initial value table, the squared last-iterate error admits a geometric transient plus remainder terms of orders $B^{-1/2}$, $L^{-1/2}$, $\alpha/B$, and $\alpha/L$ at fixed model parameters. Taking square roots yields the $B^{-1/4} + L^{-1/4}$ benchmark in FRL-480 v1.
- **Exact mismatch:** Restricted strictly to the **tabular** lookup-table setting (where coordinate-wise / $\ell_\infty$ or diagonal-weight structure holds and individual updates do not couple distinct states through shared features). In Section 4 (Conclusion, final sentence, p. 13 of v2; p. 25 of v1), Lim and Lee explicitly leave extending their analysis to **linear function approximation** (as well as off-policy and Q-learning variants) as an open problem.

### Subsequent 2024–2026 work by Lim and Lee

We audited all publicly indexed 2024–2026 preprints and publications by Han-Dong Lim and Donghwan Lee:

| Work | Date / Venue | URL | Mismatch with FRL-480 v1 |
| --- | --- | --- | --- |
| *Regularized Q-Learning* | NeurIPS 2024 (`arXiv:2202.05404`, rev. 2024–2025) | [arXiv:2202.05404](https://arxiv.org/abs/2202.05404) | Regularized linear Q-learning via switching systems; no FIFO experience replay for unregularized linear TD(0). |
| *A Finite-Time Analysis of Distributed Q-Learning* | May 2024 / rev. Jul 2025, RLC (`arXiv:2405.14078`) | [arXiv:2405.14078](https://arxiv.org/abs/2405.14078) | Tabular multi-agent distributed Q-learning; no linear features and no FIFO experience replay. |
| *Analysis of Off-Policy $n$-Step TD-Learning with Linear Function Approximation* | Feb 2025 (`arXiv:2502.08941`) | [arXiv:2502.08941](https://arxiv.org/abs/2502.08941) | Off-policy $n$-step TD under i.i.d. or streaming Markovian observations requiring sufficiently large horizon $n$; does not study continuously refreshed overlapping FIFO replay with growing $(B, L)$ at fixed $\alpha$. |
| *Understanding the Theoretical Properties of Projected Bellman Equation, Linear Q-Learning, and Approximate Value Iteration* | Apr 2025 (`arXiv:2504.10865`) | [arXiv:2504.10865](https://arxiv.org/abs/2504.10865) | Structural SNRDD analysis of linear Q-learning / PBE / AVI; no experience replay. |
| *Periodic Regularized Q-Learning* (with Hyukjun Yang) | Feb 2026 (`arXiv:2602.03301`) | [arXiv:2602.03301](https://arxiv.org/abs/2602.03301) | Periodic regularized Q-learning; different algorithm and no FIFO replay linear TD(0). |
| *A Switching System Theory of Q-Learning with Linear Function Approximation* | May 2026 (`arXiv:2605.11021`) | [arXiv:2605.11021](https://arxiv.org/abs/2605.11021) | Joint spectral radius analysis of linear Q-learning; no FIFO experience replay. |

---

## 2. Nearest prior and contemporary results

| Paper | Closest theorem / lemma | URL | Exact assumption / quantifier mismatch |
| --- | --- | --- | --- |
| **Lim & Lee (TMLR 2024 / Apr 2025)** | Theorem 3.6(1), eq. (15), pp. 10–11 | [arXiv:2306.09746v2](https://arxiv.org/pdf/2306.09746v2#page=10) | **Tabular only** (explicitly poses linear function approximation as open on p. 13). Also gives looser RMS remainder $O(B^{-1/4} + L^{-1/4})$ versus our $O(B^{-1/2} + L^{-1/2})$. |
| **Xu, Wang & Liang (NeurIPS 2020)**, *Improving Sample Complexity Bounds for (Natural) Actor-Critic Algorithms* | Algorithm 2 (Minibatch-TD) & Theorem 1, p. 6 | [NeurIPS 2020 PDF](https://proceedings.neurips.cc/paper_files/paper/2020/file/2e1b24a664f5e9c18f407b2f9c73e821-Paper.pdf#page=6) / [arXiv:2005.03557](https://arxiv.org/abs/2005.03557) | Uses **fresh non-overlapping consecutive minibatches** drawn directly from the Markov chain (and projects critic iterates onto a bounded ball); does not reuse a continuously refreshed overlapping FIFO buffer of size $B$. |
| **Nakul, Li & Pananjady (Jan 2026)**, *Multiscale Replay: A Robust Algorithm for Stochastic Variational Inequalities with a Markovian Buffer* | Section 5.2, Corollary 3, Algorithm 1, p. 15 | [arXiv:2601.01502v1](https://arxiv.org/pdf/2601.01502v1#page=15) | Uses **Multiscale Experience Replay (MER)** with deterministic multiscale index spacing, epoch restarts, and **projected/constrained** iterates on a fixed buffer; does not analyze unprojected simultaneous uniform-with-replacement minibatch updates from a continuously refreshed FIFO buffer. |
| **Srikant & Ying (COLT 2019)**, *Finite-Time Error Bounds for Linear Stochastic Approximation and TD Learning* | Theorem 7, eq. (12), & Corollary 11, pp. 8–12 | [PMLR v99 PDF](https://proceedings.mlr.press/v99/srikant19a/srikant19a.pdf#page=8) | Streaming unprojected constant-step linear TD with **no replay buffer**. Requires $\kappa_1 \alpha \tau + \alpha \gamma_{\max} \le 0.05$ with steady-state error $O(\alpha \tau)$. Embedding a FIFO buffer as an augmented Markov chain inflates the mixing horizon to $\tau_{\mathrm{aug}} = \Theta(B)$, violating the requirement that $\alpha_0$ be independent of $B$ and $L$. |
| **Huo, Chen & Xie (Aug 2023)**, *Bias and Extrapolation in Markovian Linear Stochastic Approximation with Constant Stepsizes* | Theorem 4.1, eqs. (4.2)–(4.4), p. 8 | [arXiv:2210.00953v3](https://arxiv.org/pdf/2210.00953v3#page=8) | Streaming Markovian LSA without replay. Requires $\alpha \tau_\alpha$ sufficiently small and gives asymptotic variance $O(\alpha \tau_\alpha)$; naive application to the augmented buffer chain again couples $\alpha_0$ to $B^{-1}$ and leaves fixed-$\alpha$, growing-$(B, L)$ uniform control unresolved. |
| **Samsonov, Tiapkin, Naumov & Moulines (COLT 2024)**, *Improved High-Probability Bounds for the Temporal Difference Learning Algorithm via Exponential Stability*; **Durmus, Moulines, Naumov & Samsonov (Math. Oper. Res. 2025; COLT 2021; NeurIPS 2021)**; **Kaledin et al. (2020)** | Exponential stability of Markov random matrix products & Polyak–Ruppert averaged LSA/TD bounds | [arXiv:2310.14286](https://arxiv.org/abs/2310.14286) | Streaming Markovian linear TD/LSA without a FIFO replay buffer; step-size stability threshold scales inversely with the input chain's mixing time (blocking naive augmented-buffer reduction), and variance reduction relies on **Polyak–Ruppert tail averaging** rather than last-iterate minibatch replay. |
| **Di Castro Shashua, Mannor & Di Castro (ICML 2022)**, *Analysis of Stochastic Processes through Replay Buffers* | Theorems 2–3, Section 4, p. 7 | [PMLR v162 PDF](https://proceedings.mlr.press/v162/di-castro22a/di-castro22a.pdf#page=7) / [arXiv:2206.12848](https://arxiv.org/abs/2206.12848) | Models a rolling replay buffer as an augmented Markov chain for actor-critic, but establishes only **asymptotic almost-sure convergence** under **diminishing step sizes** (average-reward setting), not non-asymptotic constant-step last-iterate error bounds uniform in growing $(B, L)$. |
| **Patil, Prashanth, Nagaraj & Precup (AISTATS 2023)**, *Finite Time Analysis of Temporal Difference Learning with Linear Function Approximation: Tail Averaging and Regularisation* | Introduction, p. 2, & Theorem 1, eqs. (14)–(15), p. 5 | [PMLR v206 PDF](https://proceedings.mlr.press/v206/patil23a/patil23a.pdf#page=2) | Uses **independent (i.i.d.) observations** and **tail averaging**; explicitly flags analyzing linear TD under replay strategies as future work. |
| **Lakshminarayanan & Szepesvári (AISTATS 2018)**, *Linear Stochastic Approximation: How Far Does Constant Step-Size and Iterate Averaging Go?* | Main MSE theorem | [arXiv:1709.04073](https://arxiv.org/abs/1709.04073) | Idealizes experience replay as exact **i.i.d.** draws from the stationary distribution and relies on **Polyak–Ruppert iterate averaging**; does not analyze finite-$B$ overlapping FIFO Markovian correlation or last-iterate error. |
| **Bhandari, Russo & Singal (COLT 2018 / Oper. Res. 2021)**, *A Finite Time Analysis of Temporal Difference Learning with Linear Function Approximation* | Theorems 2–3 (constant-step & projected Markovian TD) | [arXiv:1806.02450](https://arxiv.org/abs/1806.02450) | Streaming single-sample Markovian TD (no replay buffer), using projection and/or iterate averaging, with constant-step remainder scaling with $\alpha \tau_{\mathrm{mix}}$. |
| **Bresler, Jain, Nagaraj, Netrapalli & Wu (2020)**; **Kowshik, Nagaraj, Jain & Netrapalli (NeurIPS 2021 / ICLR 2022)** | Reverse Experience Replay (RER) for Markovian linear regression and linear-MDP Q-learning | [arXiv:2002.07727](https://arxiv.org/abs/2002.07727) / [arXiv:2106.02685](https://arxiv.org/abs/2106.02685) | Processes buffers in **reverse chronological order** in non-overlapping blocks to exploit a backward martingale property; addresses a fundamentally different procedure from standard forward-refreshed overlapping FIFO uniform random minibatch replay. |
| **Szlak & Shamir (2021/2022)**, *Convergence Results for Q-Learning with Experience Replay* | Corollary 1 & Section 6 | [arXiv:2112.04213](https://arxiv.org/pdf/2112.04213v1#page=11) | Tabular Q-learning with replay (non-constant or horizon-dependent step regimes / growing occupancy), not constant-step linear TD(0). |
| **Prioritized / deep-RL replay preprints (2024–2025)** (e.g., ReaPER, Uncertainty PER, `arXiv:2506.09270`, WMAR) | Empirical / heuristic prioritized or sliding-window replay methods | [arXiv:2506.09270](https://arxiv.org/abs/2506.09270) | Non-uniform prioritization heuristics or deep-RL empirical methods; no non-asymptotic theorem for constant-step linear TD(0) with uniform FIFO replay. |

### Why standard Markovian LSA theorems do not cover FRL-480 v1

A recurring misconception is that FRL-480 v1 follows immediately by applying black-box Markovian linear stochastic approximation theorems (Srikant & Ying 2019; Durmus et al. 2021/2025; Huo, Chen & Xie 2023; Samsonov et al. 2024) to the augmented Markov chain $\widetilde{S}_k = (Z_{k+1}, \dots, Z_{k+B})$. That reduction **fails structurally**: the augmented chain's mixing time scales linearly with the buffer length ($\tau_{\mathrm{aug}} = \Theta(B)$), because two snapshots separated by fewer than $B$ steps share transitions. Any theorem requiring $\alpha \tau_{\mathrm{aug}} \le c$ therefore forces $\alpha = O(1/B) \to 0$, violating FRL-480's central quantifier requirement that $\alpha_0 > 0$ be **independent of $B$ and $L$** and that $\alpha \in (0, \alpha_0]$ remain fixed as $B, L \to \infty$. Resolving FRL-480 v1 requires exploiting two properties specific to consecutive FIFO replay: (1) pathwise telescoping of the empirical buffer operator $\bar{A}_k$ and its second moment against the empirical feature covariance $\hat{\Sigma}_k$, and (2) interleaved modulo-$B$ block decomposition so exponential stability depends on the *base chain's* mixing constant $c_*$ rather than $B$.

---

## 3. Publicly indexed AI and formal-proof search

Searches for `"FRL-480"`, `frontierrltheory.com`, `"We-Solve"`, `"Hexagon"`, `"MathAudit"`, and Lean 4 / Mathlib formalizations of temporal-difference learning with experience replay located **no prior proof, disproof, or formalization** as of 2026-12-22.

---

## 4. Actual search log (2026-12-22)

All queries below were executed via `search_web` on `2026-12-22`:

1. `"Finite-Time Analysis of Temporal Difference Learning with Experience Replay" "Lim" "Lee" 2306.09746` — confirmed TMLR 2024 publication and arXiv:2306.09746v2 tabular scope.
2. `"Lim" "Lee" "experience replay" "linear" "temporal difference" 2024 OR 2025 OR 2026` — confirmed no linear-FA FIFO-replay follow-up to 2306.09746.
3. `"experience replay" "linear TD" OR "linear temporal difference" "constant step" OR "fixed step" "buffer" "batch"` — surfaced Lim & Lee (2024) and classical LSA references; no matching linear-FA FIFO theorem.
4. `"2e1b24a664f5e9c18f407b2f9c73e821" OR ("Xu" "Wang" "Liang" NeurIPS 2020 "TD" OR "actor-critic" "batch")` — verified Xu, Wang & Liang (NeurIPS 2020 / `arXiv:2005.03557`) Algorithm 2 uses fresh consecutive minibatches, not overlapping FIFO replay.
5. `"Multiscale replay" "Nakul" "Pananjady" 2601.01502 "linear" "TD" OR "policy evaluation"` — verified `arXiv:2601.01502` uses deterministic multiscale spacing, restarts, and projection.
6. `"FIFO" "experience replay" "temporal difference" "finite-time" OR "finite-sample" "linear"` — confirmed no matching finite-time linear-TD FIFO result.
7. `"Finite-Time Analysis of Temporal Difference Learning with Experience Replay" cited OR citing OR "Lim and Lee"` — checked citing/related records for Lim & Lee (2024); no linear-FA resolution located.
8. `"Han-Dong Lim" "Donghwan Lee" 2024 OR 2025 OR 2026 arXiv` — inventoried 2024–2026 coauthored preprints (`2405.14078`, `2504.10865`, `2202.05404`).
9. `"experience replay" "linear function approximation" "temporal difference" "finite-time" arXiv 2024 OR 2025 OR 2026` — returned only Lim & Lee (`2306.09746v2`).
10. `"Samsonov" OR "Durmus" OR "Moulines" OR "Kaledin" "experience replay" "TD" OR "linear stochastic approximation"` — verified streaming Markovian LSA / Polyak–Ruppert scope, no FIFO replay.
11. `"Bhandari" "Russo" "Singal" "experience replay" OR ("Kowshik" "Nagaraj" "Jain" "reverse experience replay" "TD")` — verified streaming TD (Bhandari et al.) and Reverse Experience Replay (Kowshik et al.).
12. `"FRL-480" OR ("temporal difference" "experience replay" "Lean" OR "Mathlib" OR "We-Solve" OR "Hexagon")` — confirmed zero publicly indexed AI claims or Lean 4 formalizations.
13. `"experience replay" "linear stochastic approximation" arXiv OR NeurIPS OR ICML OR COLT OR TMLR` — verified Lakshminarayanan & Szepesvári (`1709.04073`) i.i.d. idealization and Zhang & Sutton empirical study.
14. `"replay buffer" "temporal difference" "linear" "constant step-size" OR "constant stepsize" OR "fixed step"` — no new matching resolution.
15. `"experience replay" "TD(0)" "linear" "finite-time" OR "finite-sample" OR "non-asymptotic"` — no new matching resolution.
16. `"Donghwan Lee" "experience replay" 2024 OR 2025 OR 2026` — returned only `2306.09746` / TMLR 2024.
17. `"2306.09746" "linear" OR "function approximation" OR "Lim and Lee (2024)" OR "Lim & Lee (2024)"` — surfaced Lim & Lee's linear Q-learning / switching-system papers (`2504.10865`, `2605.11021`); none treat FIFO replay linear TD(0).
18. `"buffer size" "batch size" "temporal difference" "linear" "Markov" 2023 OR 2024 OR 2025 OR 2026` — no matching resolution.
19. `site:arxiv.org "experience replay" "temporal difference" "linear" 2024 OR 2025 OR 2026` — surfaced Lim & Lee (`2306.09746v2`), ReaPER / Uncertainty PER (`2506.09270`), and off-policy $n$-step TD (`2502.08941`).
20. `site:arxiv.org "Han-Dong Lim" "Donghwan Lee"` — full arXiv inventory (`2202.05404`, `2207.12217`, `2302.09875`, `2306.09746`, `2405.14078`, `2504.10865`, `2602.03301`).
21. `site:arxiv.org "replay buffer" "linear stochastic approximation" OR "linear TD"` — verified `1709.04073`, `1902.00923`, `2206.12848`.
22. `"Samsonov" "temporal difference" "exponential stability" OR "high-probability" 2024 OR 2025 OR 2026` — verified COLT 2024 (`2310.14286`) streaming TD + tail averaging.
23. `"Lakshminarayanan" "Szepesvari" "Linear Stochastic Approximation" "experience replay" OR "Patil" "Prashanth" "Nagaraj" "tail averaging"` — verified AISTATS 2018 & AISTATS 2023 i.i.d. + averaging scope.
24. `"Kaledin" OR "Moulines" OR "Durmus" "linear stochastic approximation" "Markov" "constant step" 2024 OR 2025 OR 2026` — verified Math. Oper. Res. 2025 & COLT/NeurIPS 2021 streaming Markovian LSA scope.
25. `"2502.10925" "TD" OR "experience replay" OR "buffer"` — ruled out search-snippet ID collision (`2502.10925` is an astrophysics paper; actual Lim & Lee off-policy $n$-step paper is `2502.08941`).
26. `"2306.09746v2" "Conclusion" OR "Theorem 3.6" OR "linear" OR "function approximation"` — re-verified Theorem 3.6 tabular scope and conclusion.
27. `"2601.01502" "Corollary 3" OR "Algorithm 1" OR "Section 5.2" OR "Section 7" "Nakul"` — re-verified MER algorithm mismatch.
28. `"2005.03557" OR "Improving Sample Complexity Bounds for (Natural) Actor-Critic Algorithms" "Algorithm 2" "Theorem 1" "mini-batch" OR "TD"` — re-verified fresh consecutive batch mismatch.
29. `"2306.09746" "citations" OR "cited by" OR "OpenReview" TMLR` — verified OpenReview TMLR venue (`DwgRm72GQF`, Aug 2024).
30. `"experience replay" "linear TD" "buffer size" "batch size" OR "minibatch" "last iterate" OR "final iterate"` — confirmed no linear-FA resolution beyond Lim & Lee's tabular analysis.
31. `"DwgRm72GQF" "linear" OR "function approximation" OR "Lim" "Lee"` — surfaced Lim & Lee's 2025–2026 linear Q-learning and off-policy $n$-step papers.
32. `"Analysis of Off-Policy" "TD-Learning" "Linear Function Approximation" "experience replay" arXiv` — traced to Lim & Lee's off-policy $n$-step paper.
33. `"Lazaric" OR "Szlak" OR "Shamir" OR "Bresler" "experience replay" "TD" OR "temporal difference" "linear"` — verified Bresler et al. (2020) and Szlak & Shamir (2021).
34. `"frontierrltheory.com" "frl-480" OR "FRL-480"` — no prior public solution indexed.
35. `"Lim" "Lee" "2024" "Finite-Time Analysis of Temporal Difference Learning with Experience Replay" "2025" OR "2026"` — confirmed bibliographic stability through April 2025 v2.
36. `"Huo" "Chen" "Xie" "2210.00953" "experience replay" OR ("Srikant" "Ying" "1902.00923" "replay")` — verified streaming Markovian LSA scope.
37. `site:arxiv.org "Analysis of Off-Policy" "n-Step TD-Learning with Linear Function Approximation" "Lim" "Lee"` and `"2502.08941" "i.i.d." OR "Markovian" OR "replay" OR "buffer" OR "Theorem"` — verified `arXiv:2502.08941` analyzes off-policy $n$-step TD under i.i.d. or streaming Markovian data for large $n$, not constant-step FIFO replay with growing $(B, L)$.
38. `"A Switching System Theory of Q-Learning with Linear Function Approximation" "Lim" "Lee"` — verified `arXiv:2605.11021` studies linear Q-learning JSR stability without FIFO replay.
39. `"Analysis of Stochastic Processes through Replay Buffers" "Di Castro" "Mannor" "Theorem 2" OR "Theorem 3"` — verified ICML 2022 diminishing-step almost-sure actor-critic scope.
40. `"experience replay" "temporal difference" "FIFO" OR "sliding window" OR "rolling buffer" 2024 OR 2025 OR 2026 arXiv` and `"unprojected" "linear TD" OR "linear temporal difference" "experience replay" OR "replay buffer"` — confirmed no competing constant-step linear TD FIFO replay resolution.

**Coverage limitations:** Full PDF text of several newly posted 2026 preprints (e.g., `arXiv:2602.03301`, `arXiv:2605.11021`) was assessed from abstracts and indexed summaries rather than full page-by-page downloads, though their abstracts establish distinct problem settings (regularized/switching linear Q-learning rather than unregularized on-policy linear TD(0) with FIFO replay). Direct citation-graph scraping behind paywalled academic databases was not performed.

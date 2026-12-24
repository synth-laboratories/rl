# Literature and Novelty Audit — FRL-437 v1

- **Question:** FRL-437 v1 (*How quickly does cross-entropy TD approach zero successor probabilities?*)
- **Review date:** 2026-12-23
- **Audit verdict:** **No matching public resolution located as of 2026-12-23.** The sharp four-regime instance-wise rate classification $R_k = \Theta(k^{-\min(b, 2(1-b))})$ (and universal zero-entry boundary rate $R_k^{(Z)} = \Theta(k^{-2(1-b)})$) for the unmodified sampled tabular softmax cross-entropy TD recursion with power-law step sizes $\alpha_k = c(k+1)^{-b}$, $b \in (1/2, 1)$, appears open in the surveyed literature. Independent human technical review and priority confirmation remain outstanding.

---

## 1. Parent Source and Version Check

- **Primary source:** Shantanu Thakoor, Mark Rowland, Diana Borsa, Will Dabney, Rémi Munos, and André Barreto, *Generalised Policy Improvement with Geometric Policy Composition*, ICML 2022 (PMLR 162, `thakoor22a`) / `arXiv:2206.08736v1` (posted 2022-06-17, 36 pp., archived SHA-256 `ea7753e47208bbd4c85045f0d1bf0f04fc8321c5d60189eff429dcfb8a712369`).
  - URLs: <https://arxiv.org/pdf/2206.08736v1#page=27> and <https://proceedings.mlr.press/v162/thakoor22a/thakoor22a.pdf>.
  - **Version status:** No `v2` revision on arXiv was found as of 2026-12-23; the ICML 2022 proceedings version (`thakoor22a`) and `arXiv:2206.08736v1` contain the same tabular cross-entropy TD (CETD) convergence result (**Theorem 6.3**, p. 7; proof in **Appendix C.1**, pp. 25–27) and empirical discussion (**Figure 9**, p. 27).
  - **What is proved there:** Theorem 6.3 proves **almost-sure convergence** of the synchronous tabular CETD iterates $\mu_k(\cdot \mid x, a) \to \mu_\gamma^\pi(\cdot \mid x, a)$ under Robbins–Monro step sizes ($\sum \alpha_k = \infty$, $\sum \alpha_k^2 < \infty$), via a KL Lyapunov function and the Robbins–Siegmund theorem.
  - **What is left open there:** In Appendix C.1 (p. 27, discussion of Figure 9, using $\alpha_k = 0.75 (k+1)^{-0.6}$), the authors observe empirically that zero-probability target entries converge especially slowly and explicitly write that *"further work to develop a finer-grained understanding of the asymptotic performance of this algorithm (such as asymptotic covariance and/or convergence rate)"* remains open.
  - **Attribution split:** The qualitative convergence-rate direction and boundary-slowdown observation belong to Thakoor et al. (2022). The exact quantitative formulation—mean squared probability error $R_k$, power-law step-size family $\alpha_k = c(k+1)^{-b}$ ($c > 0$, $b \in (1/2, 1)$), and fixed-instance sharp asymptotic order $\Theta(\cdot)$ distinguishing boundary and interior targets—is FrontierRL's editorial specification in FRL-437 v1.

---

## 2. Closest Prior Results and Exact Mismatches

| Prior work (date) | Locator & direct URL | What is proved | Exact mismatch with FRL-437 v1 |
| --- | --- | --- | --- |
| **Thakoor et al.** (ICML 2022 / arXiv 2022-06-17) | Theorem 6.3 (p. 7) & Appendix C.1, Fig. 9 (p. 27), <https://arxiv.org/pdf/2206.08736v1#page=27> | Almost-sure convergence of tabular synchronous CETD under $\sum \alpha_k = \infty$, $\sum \alpha_k^2 < \infty$. | Qualitative convergence only; derives no quantitative rate ($O/\Omega/\Theta$) for $R_k$ or $R_k^{(Z)}$, no $b = 2/3$ crossover, and no characterization of backup variance $(\mathrm{V})$. |
| **Mei, Xiao, Dai, Li, Szepesvári, Schuurmans** (NeurIPS 2020) | *Escaping the Gravitational Pull of Softmax*, Section 5, Eq. (11) & Fig. 4 (p. 7), <https://proceedings.neurips.cc/paper/2020/file/f1cf2a082126bf02de0b307778ce73a7-Paper.pdf#page=7> | Exact-gradient descent on cross-entropy loss with deterministic one-hot targets loses linear convergence near the simplex boundary due to non-uniform Łojasiewicz degeneration ("softmax damping"). | **Fixed, non-bootstrapped** targets and **exact deterministic gradients** (constant step size, supervised classification/bandit setup). Does not analyze coupled Bellman bootstrapping $(I - \gamma Q)$, stochastic rowwise sampling $(X', A', Y)$, power-law steps $\alpha_k = c(k+1)^{-b}$, or the competition between boundary bias $k^{-2(1-b)}$ and interior backup variance $k^{-b}$. |
| **Kastner, Rowland, Tang, Erdogdu, Farahmand** (ICML 2025, PMLR 267) | *Categorical Distributional RL with Kullback-Leibler Divergence: Convergence and Asymptotics*, Propositions 6.1 (p. 6) & 6.5 (p. 7), <https://www.cs.toronto.edu/~erdogdu/papers/cd-rl.pdf#page=6> | Prop. 6.1 proves asymptotic normality ($\sqrt{k}$-scaling / $k^{-1}$ MSE under $\alpha_k \propto k^{-1}$) for scalar value estimates from categorical Monte Carlo under **strictly positive** target masses; Prop. 6.5 analyzes a **preconditioned** KL-CDRL TD update. | Three structural mismatches: (i) Prop. 6.1 requires strictly positive target probabilities (excludes boundary targets $(\mathrm{Z})$) and studies Monte Carlo rather than bootstrapped TD; (ii) Prop. 6.5 modifies the update with a preconditioner to recover contraction/normality, whereas FRL-437 freezes the **unmodified** softmax logit recursion; (iii) focuses on scalar return distributions over fixed value atoms rather than the four-regime boundary/variance rates $k^{-\min(b, 2(1-b))}$ of successor visitation probabilities. |
| **Rowland, Bellemare, Dabney, Munos, Teh** (AISTATS 2018) | *An Analysis of Categorical Distributional Reinforcement Learning*, <https://proceedings.mlr.press/v84/rowland18a.html> | Contraction of the projected categorical Bellman operator in Cramér distance and asymptotic convergence of sample-based categorical TD. | Uses Cramér-distance contraction and a projected return-distribution operator; does not analyze softmax logit updates under KL/cross-entropy or boundary rates at zero probabilities. |
| **Bellemare, Dabney, Rowland** (MIT Press 2023) | *Distributional Reinforcement Learning*, <https://www.distributional-rl.org/> | Comprehensive synthesis of categorical and quantile distributional RL operators, Cramér/Wasserstein contractions, and cross-entropy loss mechanics. | Does not derive the sharp $k^{-\min(b, 2(1-b))}$ or $k^{-2(1-b)}$ last-iterate rates for sampled tabular softmax CETD of successor measures. |
| **Rowland, Munos, Azar, Tang, Ostrovski, Harb, Dabney, Bellemare** (JMLR 2024) | *An Analysis of Quantile Temporal-Difference Learning*, <https://www.jmlr.org/papers/v25/23-0154.html> | Convergence analysis of quantile TD (QTD) via stochastic approximation. | Analyzes quantile regression / Wasserstein targets for scalar returns, not softmax cross-entropy TD for successor measures. |
| **Farebrother, Orbay, Vuong, Taïga, Chebotar, Xiao, Irpan, Levine, Castro, Faust, Kumar, Agarwal** (ICML 2024) | *Stop Regressing: Training Value Functions via Classification for Scalable Deep RL*, <https://proceedings.mlr.press/v235/farebrother24a.html> | Empirical scaling study of categorical cross-entropy (HL-Gauss) for deep RL value functions. | Primarily empirical; uses Gaussian-smoothed (strictly positive) histogram targets for scalar values rather than exact tabular successor targets with zero entries, and derives no tabular power-law last-iterate rate theorem. |
| **Farebrother, Pirotta, Tirinzoni, Munos, Lazaric, Touati** (arXiv 2025-03-12) | *Temporal Difference Flows*, `arXiv:2503.09817v1`, Theorem 1 & Corollary 1 (p. 6), <https://arxiv.org/pdf/2503.09817v1#page=6> | Contraction in Wasserstein distance for an idealized flow-matching update learning geometric horizon models (successor measures) when the flow-matching objective is minimized **exactly** at each step. | Different algorithm (continuous-time flow matching rather than tabular softmax logit CETD) and assumes exact minimization per iteration (no sampled stochastic approximation step size $\alpha_k = c(k+1)^{-b}$ or simplex-boundary logit damping). |
| **Janner, Mordatch, Levine** (NeurIPS 2020) | *$\gamma$-Models: Generative Temporal Difference Learning for Infinite-Horizon Prediction*, `arXiv:2010.06575`, <https://arxiv.org/abs/2010.06575> | Introduces generative infinite-horizon successor models ($\gamma$-models) and Bellman equations for discounted state distributions. | No finite-time or sharp asymptotic convergence rate analysis for tabular softmax cross-entropy TD. |
| **Ayoub et al.** (2025/2026) | *Rectifying Regression in Reinforcement Learning*, arXiv/OpenReview | Compares empirical cross-entropy (log-loss) vs. squared loss for value regression, showing $O(1/n)$ empirical risk minimization rates aligned with MAE near bounded endpoints. | Analyzes batch empirical risk minimization (ERM) rather than iterative bootstrapped softmax logit stochastic approximation with step size $\alpha_k = c(k+1)^{-b}$, where logit damping forces the strictly slower $\Theta(k^{-2(1-b)})$ boundary rate. |

---

## 3. Search Log (Executed 2026-12-23)

All web queries were executed on **2026-12-23** using `search_web`, covering arXiv, PMLR/ICML/NeurIPS/AISTATS/JMLR proceedings, OpenReview, author manuscripts, adjacent optimization literature, and publicly indexed AI/formal-proof registries:

1. `"Generalised Policy Improvement with Geometric Policy Composition" Thakoor "cross-entropy" convergence rate`
   - Confirmed ICML 2022 (`thakoor22a`) and `arXiv:2206.08736`: Theorem 6.3 proves almost-sure convergence via Lyapunov + Robbins–Siegmund; explicitly leaves asymptotic covariance and convergence rates open.
2. `"thakoor22a" OR "2206.08736" "cross-entropy" "Appendix C" "Figure 9" OR "Theorem 6.3"`
   - Confirmed Appendix C contains the tabular CETD proof and Figure 9 discussion; no subsequent rate proof attached to the proceedings version.
3. `"arXiv:2206.08736" OR "2206.08736v2" Thakoor Rowland Borsa Dabney Munos Barreto`
   - Checked for updated revisions (`v2` or errata); only `v1` and ICML 2022 PMLR v162 located.
4. `"geometric horizon model" OR "Geometric Policy Composition" "cross-entropy" 2023 OR 2024 OR 2025 OR 2026 convergence rate`
   - Traced forward citations on GHMs and CETD through 2026; located asymptotic/generative follow-ups (including TD Flows), no sharp tabular rate proof.
5. `"Categorical Distributional Reinforcement Learning with Kullback-Leibler Divergence" Kastner Rowland Erdogdu Farahmand`
   - Verified ICML 2025 (PMLR 267) publication and scope (preconditioned KL-CDRL convergence and asymptotic variance).
6. `Kastner Rowland "Proposition 6.1" OR "Proposition 6.5" "Categorical Distributional" KL divergence "preconditioned"`
   - Confirmed Propositions 6.1 and 6.5 treat strictly positive Monte Carlo targets and preconditioned TD updates, not unmodified boundary CETD.
7. `"Categorical Distributional Reinforcement Learning with Kullback-Leibler Divergence" "zero" OR "boundary" OR "successor"`
   - Checked specifically for boundary/zero-target or successor-measure extensions in Kastner et al. (2025); none located.
8. `Tyler Kastner Murat Erdogdu Amir-massoud Farahmand 2025 OR 2026 distributional RL KL divergence convergence rate`
   - Checked for 2025–2026 follow-up preprints by the same author group; only the ICML 2025 paper located.
9. `"An Analysis of Categorical Distributional Reinforcement Learning" Rowland AISTATS 2018 cross-entropy KL divergence rate`
   - Confirmed Cramér-distance contraction framework; no KL-logit boundary rate.
10. `Mark Rowland 2024 OR 2025 OR 2026 "JMLR" OR "arXiv" "categorical" OR "cross-entropy" OR "quantile" temporal difference convergence rate`
    - Located Rowland et al. JMLR 2024 (*An Analysis of Quantile Temporal-Difference Learning*); different algorithm (quantile TD).
11. `Bellemare Dabney Rowland "Distributional Reinforcement Learning" cross-entropy categorical TD convergence rate zero probability`
    - Confirmed MIT Press 2023 textbook discusses Cramér contraction and KL/cross-entropy support-mismatch hazards, without a tabular softmax CETD rate theorem.
12. `"Stop Regressing: Training Value Functions via Classification" Farebrother ICML 2024 cross-entropy TD convergence rate theory`
    - Confirmed ICML 2024 HL-Gauss classification-value study is empirical and uses smoothed positive targets; surfaced *Rectifying Regression in Reinforcement Learning* (checked next).
13. `"Temporal Difference Flows" Farebrother 2503.09817 successor measure convergence rate`
    - Confirmed `arXiv:2503.09817` proves Wasserstein contraction for exact per-step flow-matching updates, not sampled softmax CETD.
14. `"Rectifying Regression in Reinforcement Learning" cross-entropy convergence rate`
    - Checked Ayoub et al. (2025/2026): analyzes empirical log-loss minimization ($O(1/n)$ ERM rate), not iterative softmax-logit TD stochastic approximation.
15. `"Escaping the Gravitational Pull of Softmax" Mei Xiao Dai softmax cross-entropy boundary convergence rate stochastic`
    - Confirmed Mei et al. (NeurIPS 2020) proves deterministic exact-gradient softmax damping via non-uniform Łojasiewicz inequalities for fixed targets.
16. `"gamma-models" Janner OR "successor measure" "cross-entropy" convergence rate TD tabular`
    - Confirmed Janner et al. (2020) and successor-measure literature do not supply sharp power-law boundary/variance rates for tabular CETD.
17. `"cross-entropy" "temporal difference" OR "TD" "successor" "zero" OR "boundary" convergence rate softmax logit`
    - Broad cross-domain search across RL and optimization; no matching rate theorem located.
18. `"cross-entropy temporal-difference" OR "cross-entropy TD" convergence rate 2024 OR 2025 OR 2026 arXiv`
    - Confirmed 2024–2026 arXiv literature still notes explicit CETD convergence rates as open.
19. `"softmax" "cross-entropy" "step size" "boundary" OR "zero probability" stochastic gradient convergence rate polynomial power-law`
    - Checked general stochastic optimization literature on softmax cross-entropy boundary rates; no matching coupled TD or $k^{-\min(b, 2(1-b))}$ theorem located.
20. `"FRL-437" OR "zero successor probabilities" OR "cross-entropy TD" Hexagon OR "We-Solve" OR MathAudit OR Lean4`
    - Checked publicly indexed AI-proof and formal-verification registries (Hexagon, We-Solve, MathAudit, Lean 4); no prior public solution or formalization of FRL-437 located.

---

## 4. Coverage Limitations and Priority Notice

- Web-indexed search summaries cannot exhaustively inspect paywalled manuscripts, unindexed technical reports, dissertations, workshop posters, private repositories, or papers uploaded very shortly before 2026-12-23.
- In particular, full PDF text of Ayoub et al. (2025/2026) and the complete proceedings appendix of Kastner et al. (ICML 2025) were audited via indexed summaries and the archived metadata in `question.json` rather than direct full-PDF downloads.
- Accordingly, this audit concludes only that **no matching public resolution was located as of 2026-12-23**. Independent human literature and priority verification remain required prior to any public priority claim.

# Can a regression-oracle-efficient online RL algorithm learn under coverability and Bellman completeness without weight-function realizability?

FRL-729 · Revision 1 · Open question · Adapted from the formulation of 11 Mar 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-729.html)

Exploration › Oracle-efficient online exploration under coverability · Pure online episodic RL with Bellman completeness and regression oracles · Sample and regression-oracle complexity

Under coverability and Bellman completeness, GOLF is statistically optimal yet relies on intractable global optimism over version spaces. Existing computationally efficient coverability algorithms require either model realizability, weight-function realizability, or local-simulator resets—leaving pure-online regression-oracle efficiency under Bellman completeness alone open.

## Formulation

Consider an episodic finite-horizon MDP M* with bounded coverability C_cov(M*) = max_{h in [H]} inf_{μ in Δ(X × A)} sup_{π, x, a} d_h^{M*,π}(x, a) / μ(x, a) ≤ C (or L1-coverability). The learner has pure online trajectory access (no local simulator or state resets), a value-function class F satisfying Bellman completeness (T_h F_{h+1} ⊆ F_h) and optimal value realizability (Q* in F), and access only to standard square-loss regression oracles over F and policy optimization over Π—without model realizability (M* in M) or density-ratio/weight-function realizability (w_h^t in W).

$$
\bigl(C_{\mathrm{cov}}(M^*)\le C\bigr)\ \wedge\ \bigl(\mathcal{T}_h\mathcal{F}_{h+1}\subseteq\mathcal{F}_h,\ Q^*\in\mathcal{F}\bigr)\ \Longrightarrow\ \mathrm{poly}\bigl(C,H,\log|\mathcal{F}|,\varepsilon^{-1}\bigr)\text{ episodes and regression-oracle calls}.
$$

What are the weakest representation conditions for computationally efficient pure-online exploration under coverability—specifically, does there exist a regression-oracle-efficient online RL algorithm achieving poly(C, H, log |F|, ε^(−1)) episodes and oracle calls under coverability and Bellman completeness alone, without weight-function or model realizability?

## What the evidence establishes

- **Xie et al. · 9 Oct 2022** · [Section 3.1, Theorem 1, p. 6, p. 6](<https://arxiv.org/pdf/2210.04157v1#page=6>) — Proves GOLF achieves Õ(√(C_cov H^2 T log |F|)) online regret under coverability and Bellman completeness, but relies on computationally intractable global optimism.
- **Mhammedi et al. · 26 Apr 2024** · [Section 3.2, Theorem 3.1, p. 5, and Section 5, p. 14, p. 14](<https://arxiv.org/pdf/2404.15417v2#page=14>) — Achieves regression-oracle-efficient RL under pushforward coverability and Bellman completeness via RVFS only by granting local-simulator resets, noting pure-online global optimism remains open.
- **Amortila et al. · 4 Jun 2024** · [Theorems 3.1–3.2, p. 7, p. 7](<https://arxiv.org/pdf/2401.09681v2#page=7>) — Replaces Bellman completeness with density-ratio realizability under coverability (GLOW), still relying on weight-function realizability rather than value-function regression alone.
- **Amortila et al. · Jul 2024** · [Section 5, Theorem 5.1, p. 7, Discussion, p. 8, and Appendix CODEX.W, pp. 25–27, p. 8](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/amortila24a/amortila24a.pdf#page=8>) — Introduces computationally efficient CODEX (model-based) and CODEX.W (pushforward coverability plus weight-function realizability), explicitly posing weaker representation conditions as open.

Algorithms requiring local-simulator reset access, generative model realizability M* in M, density-ratio/weight-function realizability W, or intractable non-convex version-space optimization do not resolve pure-online regression-oracle efficiency under coverability and Bellman completeness.

## Source

Philip Amortila, Dylan J. Foster, Akshay Krishnamurthy · [Scalable Online Exploration via Coverability](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/amortila24a/amortila24a.pdf#page=8>) · ICML 2024 · Section 5, Theorem 5.1, p. 7, and Discussion, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-729) · [All questions](../../../README.md)

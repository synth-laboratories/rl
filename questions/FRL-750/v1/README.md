# Can any stationary policy extracted from Fitted Q-Iteration iterates break the Ω(H^4) horizon barrier, and what is the sharp moderate-state-space offline horizon rate?

FRL-750 · Revision 1 · Open question · Adapted from the formulation of 14 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-750.html)

Learning theory › Stationary FQI horizon barrier and moderate-state interpolation · Discounted offline RL with Bellman-complete function approximation · Horizon exponent (H^2 vs H^4) and moderate-|S| minimax sample complexity

Under realizability, Bellman completeness, and all-policy concentrability, minimax offline RL scales as Θ(H^2 / ε^2) and non-stationary reverse-order FQI matches it, whereas last-iterate and iterate-average stationary FQI provably suffer Ω(H^4 / ε^2). Whether any stationary FQI extractor breaks H^4—and how offline complexity interpolates at moderate |S| = N—remains open.

## Formulation

Consider a γ-discounted MDP with effective horizon H = (1 − γ)^(−1), bounded rewards in [0, R_max], V_max = R_max H, and a value class F satisfying Q* in F, Bellman completeness T F ⊆ F, and all-policy concentrability C under n i.i.d. offline transitions D. Fitted Q-Iteration produces iterates f_k in argmin_{f in F} L̂_D(f; f_{k-1}) for k = 1, ..., K with greedy policies π_k = π_{f_k}, seeking an ε V_max-optimal policy.

$$
\Omega\bigl(\min\{\tfrac{H^2\ln(1/\delta)}{\varepsilon^2},\tfrac{N}{H}\}\bigr)\le n_{\mathrm{off}}^*(N,H)\le \widetilde{O}\bigl(\min\{\tfrac{N C^* H}{\varepsilon^2},\tfrac{C H^2\ln(|\mathcal{F}|/\delta)}{\varepsilon^2}\}\bigr).
$$

First, does any stationary policy extractor π_stat(f_0, ..., f_K) built from FQI iterates attain Õ(C H^2 ln(|F|/δ) / ε^2), or does every stationary FQI output incur Ω(H^4 ln(1/δ) / ε^2)? Second, what is the exact minimax offline sample complexity for moderate state-space sizes |S| = N (closing the gap between min{H^2 ln(1/δ)/ε^2, N/H} and tabular Õ(N C* H / ε^2)) and for intermediate data-access models? Third, do approximate-ERM, iterate-average, and fresh-batch FQI lower bounds hold from arbitrary initializations f_0?

## What the evidence establishes

- **Chen & Jiang · 1 May 2019** · [Theorems 2–4, pp. 5–7, p. 5](<https://arxiv.org/pdf/1905.00360v1#page=5>) — Establishes the classical O(C H^4 ln(|F|/δ) / ε^2) sample complexity upper bound for Fitted Q-Iteration under realizability, Bellman completeness, and concentrability.
- **Xie & Jiang · 24 Aug 2020** · [Section 3, Theorem 2, pp. 5–9, p. 6](<https://arxiv.org/pdf/2003.03924v4#page=6>) — Introduces minimax squared Bellman optimality minimization (MSBO), attaining O(C H^2 ln(|F|/δ) / ε^2) offline sample complexity with a stationary policy by avoiding iterative Bellman drift.
- **Li et al. · 8 Mar 2024** · [Theorems 1–2, pp. 8–10, p. 8](<https://arxiv.org/pdf/2204.05275v4#page=8>) — Settles tabular model-based offline RL at Õ(|S| C* H / ε^2), anchoring the small-state-space endpoint of the moderate-|S| interpolation gap.
- **Xi & Xie · 14 Dec 2026** · [Theorems 1–2, p. 2, Theorems 6–8, pp. 17–18, and Section 5, p. 18, p. 18](<https://arxiv.org/pdf/2612.22753v1#page=18>) — Proves the Θ(H^2/ε^2) offline-vs-generative separation and the Θ(H^4/ε^2) tightness of last-iterate and iterate-average stationary FQI versus Θ(H^2/ε^2) reverse-order FQI, posing general stationary extractors, arbitrary initializations, and moderate-N interpolation as open.

Non-stationary reverse-order FQI policies, minimax Bellman-residual solvers such as MSBO, tabular-only bounds without function approximation, or lower bounds restricted to cycle initializations do not resolve stationary FQI extraction or moderate-N interpolation.

## Source

Sarina Xi, Tengyang Xie · [Closing the Horizon Gaps in Sample-Efficient Offline Reinforcement Learning with Function Approximation](<https://arxiv.org/pdf/2612.22753v1#page=18>) · arXiv 2612.22753v1 · Section 5, p. 18, Table 1 and Theorems 1–2, p. 2, and Theorems 6–8, pp. 17–18.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-750) · [All questions](../../../README.md)

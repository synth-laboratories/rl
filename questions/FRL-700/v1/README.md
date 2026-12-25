# Can a differentially private algorithm attain optimal nonsmooth stochastic convex optimization risk in near-linear Õ(n) subgradient queries across all (n, d, ε) in ℓ2 and ℓ1 geometries?

FRL-700 · Revision 1 · Open question · Adapted from the formulation of 1 Jan 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-700.html)

Optimization › Differentially private optimization · Nonsmooth Lipschitz convex DP-SCO in l2 and l1 · Subgradient query complexity at optimal risk

While smooth DP-SCO achieves optimal excess risk in O(n) queries, near-linear Õ(n) subgradient complexity for nonsmooth Lipschitz convex losses is known in ℓ2 only when n ≳ d^2 ε^{−3}, and nonsmooth ℓ1 DP-SCO still requires O(n^(3/2)) queries. Closing the remaining regimes or proving an ω(n) query lower bound remains open.

## Formulation

Let K ⊂ ℝ^d be the unit ball in norm ‖·‖_p for p in {1, 2}, and let S = (z_1, …, z_n) be drawn i.i.d. from an unknown distribution D where each f(·; z) : K → ℝ is convex and 1-Lipschitz with respect to ‖·‖_p with no smoothness assumption. An (ε, δ)-differentially private algorithm accesses S only through a subgradient oracle returning ∂f(x; z_i) and outputs x̂ in K minimizing excess population risk F(x̂) − min_{x in K} F(x), whose minimax rates are Θ̃(n^{−1/2} + √d / (ε n)) for p = 2 and Θ̃(√(log d / n) + √d / (ε n)) for p = 1.

$$
\mathbb{E}[F(\hat{x})]-F(x^*)=\widetilde{O}\!\left(\frac{\sqrt{\log d}}{\sqrt{n}}+\frac{\sqrt{d}}{\varepsilon n}\right)\quad \text{in }\widetilde{O}(n)\text{ subgradient queries for all }(n,d,\varepsilon).
$$

Does there exist an (ε, δ)-DP first-order algorithm attaining optimal nonsmooth excess population risk in Õ(n) subgradient queries across all (n, d, ε)—specifically closing the Euclidean regime n ≪ d^2 ε^{−3} and reducing nonsmooth ℓ1 DP-SCO from n^(3/2) to Õ(n)—or do nonsmoothness and privacy jointly force an unconditional ω(n) subgradient query lower bound?

## What the evidence establishes

- **Bassily et al. · 1 Mar 2021** · [Abstract, p. 1, and Section 3, Theorems 3.1–3.2, p. 6, p. 6](<https://arxiv.org/pdf/2103.01278v1#page=6>) — Establishes optimal excess risk in linear O(n) gradient queries for smooth non-Euclidean DP-SCO for p in (1, 2], leaving nonsmooth losses open.
- **Asi et al. · 2 Mar 2021** · [Section 1, Theorems 1–2, p. 2, and Appendix, p. 21, p. 2](<https://arxiv.org/pdf/2103.01516v1#page=2>) — Proves the optimal Θ̃(√(log d / n) + √d / (ε n)) excess risk for ℓ1 DP-SCO using O(n^(3/2)) gradient queries in the nonsmooth case, leaving linear-time nonsmooth ℓ1 optimization open.
- **Gopi et al. · 1 Mar 2022** · [Abstract, p. 1, Theorem 1.5, p. 5, and Open Problem, p. 6, p. 6](<https://arxiv.org/pdf/2203.00263v1#page=6>) — Shows the regularized exponential mechanism recovers optimal nonsmooth DP-SCO risk using Õ(n min(d, n)) zeroth-order queries and leaves faster query complexity open.
- **Carmon et al. · 1 Jan 2023** · [Section 1, p. 6, and Section 4, Theorems 3–4, pp. 35–39, p. 6](<https://arxiv.org/pdf/2301.00457v1#page=6>) — Introduces ReSQue Gaussian-convolution estimators with ball acceleration to reach near-linear Õ(n) subgradient complexity for nonsmooth Euclidean DP-SCO when n ≳ d^2 ε^{−3}, explicitly leaving smaller n open.

Linear-time algorithms requiring gradient smoothness, Euclidean algorithms requiring n ≳ d^2 ε^{−3}, or function-value exponential-mechanism samplers using Õ(n min(d, n)) queries do not resolve universal near-linear-time nonsmooth DP-SCO.

## Source

Yair Carmon, Arun Jambulapati, Yujia Jin, Yin Tat Lee, Daogao Liu, Aaron Sidford, Kevin Tian · [ReSQueing Parallel and Private Stochastic Convex Optimization](<https://arxiv.org/pdf/2301.00457v1#page=6>) · arXiv 2301.00457v1 · Section 1, p. 6, and Section 4, Theorem 4, p. 39.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-700) · [All questions](../../../README.md)

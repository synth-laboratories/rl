# Does online actor–critic coupling induce a persistent finite-width bias across NTK-to-mean-field scalings β in (1/2, 1], and what are the optimal layerwise scalings for deep neural Actor-Critic?

FRL-824 · Revision 1 · Conjecture · Adapted from the formulation of 25 Jan 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-824.html)

Optimization › Neural Actor-Critic width and depth scaling laws · Online SGD shallow and deep neural Actor-Critic across β in (1/2, 1] · Persistence of finite-width bias as t → ∞ and optimal deep layerwise scalings

In shallow neural actor-critic of width N with scaling exponent β in (1/2, 1], finite-width bias scales as N^(max{β − 1, 1/2 − β}) (minimized at β = 3/4) while variance scales as N^(1/2 − β) (minimized at β = 1). Unlike supervised regression where finite-width bias vanishes rapidly in time, Georgoudios, Sirignano, and Spiliopoulos conjecture that online actor–critic coupling creates a persistent bias component, and leave deep L ≥ 3 scaling laws open.

## Formulation

Consider online SGD training of a width-N shallow neural actor P_θ^N(x, a) = N^(−β) Σ_{i=1}^N B_i σ(U_i · (x, a)) and critic Q_ω^N(x, a) = N^(−β) Σ_{i=1}^N C_i σ(W_i · (x, a)) with β in (1/2, 1] interpolating between NTK (β = 1/2) and mean-field (β = 1). For β in ((2n − 1)/(2n), (2n + 1)/(2n + 2)], Theorem 3.1 derives the exact large-width asymptotic expansion P_t^N ≈ P_t^(0) + Σ_{j=1}^{n−1} N^(j(β−1)) P_t^(j) + N^(1/2 − β) P_t^(n) (and analogously for Q_t^N), with deterministic bias terms j strictly less than n and Gaussian fluctuation term j = n.

$$
\mathrm{Bias}_N(\beta,t)\asymp N^{\max\{\beta-1,\,\frac{1}{2}-\beta\}}\|(P_t^{(1)},Q_t^{(1)})\|,\qquad \liminf_{t\to\infty}\|(P_t^{(1)},Q_t^{(1)})\|>0\ \text{and deep }(\beta_1,\dots,\beta_L).
$$

First (Persistent-Bias Conjecture), does liminf_{t → ∞} ‖(P_t^(1), Q_t^(1))‖ remain strictly positive (or decay strictly slower than in supervised neural regression) due to online Markovian updates, bootstrapping, or actor–critic coupling, and what joint (N, t) → ∞ scaling determines the MSE-optimal exponent β*(N, t)? Second, what is the asymptotic bias–variance expansion and optimal layerwise scaling vector (β_1, …, β_L) for deep (L ≥ 3) neural actor-critic architectures?

## What the evidence establishes

- **Agazzi & Lu · May 2021** · [Section 3–4, pp. 4–8, p. 5](<https://openreview.net/references/pdf?id=0GD5epfQeM#page=5>) — Analyzes global optimality of single-hidden-layer neural softmax policy gradient in the mean-field limit (β = 1) without characterizing finite-width bias–variance expansions across β in (1/2, 1].
- **Zorba et al. · 1 Jun 2026** · [Section 3–4, pp. 5–9, p. 6](<https://arxiv.org/pdf/2510.14898v2#page=6>) — Proves convergence of continuous-time entropy-regularized actor-critic gradient flows without finite-width bias expansions or depth-dependent parameterization scaling.
- **Georgoudios et al. · 25 Jan 2026** · [Theorems 3.1 and 3.3, pp. 2 and 11–13, and Section 8, p. 42, p. 42](<https://arxiv.org/pdf/2601.17954v1#page=42>) — Establishes the full shallow neural actor-critic expansion across β in (1/2, 1] and leading-order convergence, explicitly conjecturing persistent finite-width bias from online actor–critic coupling and leaving multi-layer extensions open.

Supervised neural-regression bias–variance expansions, fixed-t pointwise N → ∞ expansions for shallow L = 2 networks without long-time control of higher-order bias terms, or regularized mean-field Langevin actor-critic guarantees at β = 1 alone do not resolve the persistent-bias conjecture or deep L ≥ 3 scaling laws.

## Source

Nikos Georgoudios, Justin Sirignano, Konstantinos Spiliopoulos · [Scaling Effects and Uncertainty Quantification in Neural Actor Critic Algorithms](<https://arxiv.org/pdf/2601.17954v1#page=42>) · Found. Data Sci. 2026 · arXiv 2601.17954v1 · Theorems 3.1 and 3.3, pp. 2 and 11–13, and Section 8, Conclusion, p. 42.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-824) · [All questions](../../../README.md)

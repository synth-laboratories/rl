# What are the minimax sample and deployment complexities of finding performative optima under unknown non-parametric smooth distribution maps?

FRL-703 · Revision 1 · Open question · Adapted from the formulation of 15 Feb 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-703.html)

Optimization › Performative prediction · Non-parametric smooth decision-dependent distributions · Sample and deployment complexity for performative optima

Randomized no-regret learners unconditionally reach mixed performatively stable equilibria, yet stable models can be arbitrarily suboptimal for true performative risk PR(θ). Without mixture dominance or known parametric distribution families, the sharp sample and deployment complexities of finding performative optima or stationary points remain open.

## Formulation

Let Θ ⊂ ℝ^d be a compact convex set, ℓ : Θ × Z → [0, 1] be a known smooth, γ-strongly convex loss in θ with β-Lipschitz gradient in (θ, z), and D : Θ → P(Z) be an unknown non-parametric distribution map satisfying W_1(D(θ), D(θ')) ≤ ε_perf ‖θ − θ'‖_2 (and smooth in W_2 or TV) without mixture dominance or parametric density form. Over M deployments, the learner deploys θ_t in Θ and observes n_t i.i.d. samples from D(θ_t) (total samples N = ∑ n_t), aiming to minimize performative risk PR(θ) = E_{z ~ D(θ)}[ℓ(θ; z)].

$$
\mathrm{PR}(\theta):=\mathbb{E}_{z\sim \mathcal{D}(\theta)}[\ell(\theta;z)],\qquad \theta_{\mathrm{PO}}\in\arg\min_{\theta\in\Theta}\mathrm{PR}(\theta),\qquad \|\nabla \mathrm{PR}(\hat{\theta})\|_2\le \varepsilon.
$$

For an unknown non-parametric smooth distribution map D(θ), what are the exact minimax sample complexity N*(d, ε_perf, ε) and deployment complexity M*(d, ε_perf, ε) to find an ε-stationary point (or global ε-performative optimum when PR is unimodal)? Can exploiting the known partial gradient ∇_1 ℓ(θ; z) and full sample distributions strictly beat black-box d-dimensional zeroth-order nonconvex complexity, or does non-parametric performativity force a reduction to zeroth-order optimization?

## What the evidence establishes

- **Perdomo et al. · 16 Feb 2020** · [Section 2, p. 4, and Section 3, Theorem 3.5 and Proposition 3.6, p. 9, p. 9](<https://arxiv.org/pdf/2002.06673v1#page=9>) — Formalizes performative prediction, distinguishes performative optimality from stability, and proves repeated risk minimization converges to stable points when ε_perf is strictly below γ/β.
- **Drusvyatskiy & Xiao · 23 Nov 2020** · [Section 1, p. 1, Corollary 3.1, p. 8, and Proposition 3.3, p. 9, p. 8](<https://arxiv.org/pdf/2011.11173v1#page=8>) — Analyzes stochastic algorithms for decision-dependent distributions with logarithmic deployment complexity for performative stability, highlighting the structural gap to performative optimality.
- **Izzo et al. · 15 Feb 2021** · [Section 4, Theorem 2, p. 7, and Section 6, p. 11, p. 11](<https://arxiv.org/pdf/2102.07698v1#page=11>) — Introduces Performative Gradient Descent to reach performative optima under known parametric distribution families and poses extension to non-parametric distribution maps as a core open direction.
- **Miller et al. · 17 Feb 2021** · [Section 3, Theorem 3.1, p. 6, p. 6](<https://arxiv.org/pdf/2102.08570v1#page=6>) — Shows performatively stable points can be far from performative optima and proves convexity and tractability of performative risk under mixture dominance and location-scale maps.
- **Farina & Perdomo · 27 Feb 2026** · [Section 1, Theorem 1, p. 3, and Section 5, p. 13, p. 3](<https://arxiv.org/pdf/2602.24207v1#page=3>) — Proves unconditionally that randomized no-regret learners converge to mixed performatively stable equilibria without sensitivity restrictions, sharpening the gap to true performative optimality.

Algorithms converging only to performatively stable points θ_PS (pure or mixed), or performative optimization methods assuming mixture dominance, location-scale maps, or known parametric families for D(θ), do not settle general non-parametric performative optimality.

## Source

Zachary Izzo, Lexing Ying, James Zou · [How to Learn when Data Reacts to Your Model: Performative Gradient Descent](<https://arxiv.org/pdf/2102.07698v1#page=11>) · arXiv 2102.07698v1 · Section 4, Theorem 2, p. 7, and Section 6, Future work, p. 11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-703) · [All questions](../../../README.md)

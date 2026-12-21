# Does the value of a Kalman observation have a continuous limit as discounting vanishes?

FRL-234 · Revision 1 · Conjecture · Posed 28 Jul 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-234.html)

Partial observability › Active state estimation · Scalar Kalman observation scheduling · Vanishing-discount index limit

A sensing policy must decide when the uncertainty about a hidden state justifies another observation. Does its discounted observation index approach a continuous price for an indefinitely running filter?

## Formulation

Consider a scalar Gaussian random walk with unit process-noise variance and optional observation at any fixed precision θ positive. The known state x is the current Kalman variance. Skipping a measurement sends x to x+1. Measuring sends x to (x+1)/(1+θ(x+1)). Start two trajectories at variance x, force a measurement in one and a skip in the other at step zero, then measure exactly when the current variance exceeds x. With discount β in (0,1), define mβ(x) as the reduction in discounted variance divided by the increase in discounted measurement count. Both sums use weight βᵗ at step t from zero. Call x exceptional if its denominator is 1−β for every β, as in Lemma 5.9, and regular otherwise.

$$
\lim_{\beta\uparrow1} m_\beta(x)=m(x)\in\mathbb R\qquad(x\ge 0)
$$

Does the regular limit extend to a finite continuous nondecreasing function of the variance that tends to infinity as the variance grows? The conjecture requires pointwise convergence at exceptional states and uniform convergence on compact subsets of regular states. At a Sturmian state with a nonperiodic action sequence, the limit must also agree with the values approached by periodic threshold intervals from both sides.

## What the evidence establishes

- **Niño-Mora · 28 Jul 2026** · [Proposition 5.12, following Lemma 5.9 on p. 28, p. 29](<https://arxiv.org/pdf/2607.22557v1#page=29>) — The discounted indices converge locally uniformly within regular regions. At each exceptional state the denominator is exactly 1−β and tends to zero.
- **Dance & Silander · Mar 2019** · [Theorem 1, p. 14](<https://www.jmlr.org/papers/volume20/17-185/17-185.pdf#page=14>) — At each fixed discount below one, the ratio gives the Whittle index and identifies optimal threshold policies for the single-process observation-price problem.
- **Zhao et al. · 20 Mar 2014** · [Theorem 2, p. 4](<https://arxiv.org/pdf/1312.0157v2#page=4>) — For a related linear Gaussian scheduling problem, periodic schedules approximate the average covariance cost of any feasible schedule. This addresses the full schedule cost. The index limit concerns two marginal differences.

Average-cost indexability additionally requires the optimal-action and performance metric conditions in Proposition 5.15.

## Source

José Niño-Mora · [Threshold-indexability of restless bandits with real interval state spaces: a performance-metric verification framework and long-run average analysis](<https://arxiv.org/pdf/2607.22557v1#page=30>) · arXiv 2607.22557v1 · Conjecture 5.13, with the scalar model on p. 24 and Lemma 5.9 on p. 28, p. 30.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-234) · [All questions](../../../README.md)

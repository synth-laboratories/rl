# How hard is it to compete with fast goal-reaching policies?

FRL-012 · Revision 1 · Open question · [FrontierRL](https://frontierrl.vercel.app/questions/frl-012.html)

Planning › Stochastic shortest paths · Expected hitting-time cap · Samples

What sample lower bound applies when the policy used as a benchmark has a cap on its expected time to reach the goal?

## Formulation

A generative model supplies transitions in a stochastic shortest-path problem. For a supplied threshold T, use stationary comparators whose maximum expected hitting time across states is at most T. Compare costs state by state. The best feasible comparator may depend on the starting state. If no comparator is feasible the benchmark is infinite.

$$
V^{\widehat\pi}(s)\le V^{\star,T}(s)+\varepsilon\qquad(\forall s)
$$

Find the minimax lower bound on samples for joint budget and accuracy guarantees. Let T̄ bound the optimal hitting time, or equal infinity if unknown. Require 1 ≤ T ≤ T̄ and min{B⋆/cₘᵢₙ, T̄} finite. B⋆ is the worst-state optimal cost. The ratio is infinite for zero minimum step cost.

## What the evidence establishes

- **Chen et al. · 13 Feb 2023** · [Definitions 4–5 and Theorem 6, p. 8](<https://proceedings.mlr.press/v201/chen23a/chen23a.pdf#page=8>) — The lower bound there treats zero minimum cost with no finite prior bound on optimal hitting time.
- **Chen et al. · 13 Feb 2023** · [Theorem 8, p. 10](<https://proceedings.mlr.press/v201/chen23a/chen23a.pdf#page=10>) — An upper bound involves the smaller of T and the cost-based hitting-time bound.

The hitting-time constraint governs the comparator. Requiring the returned policy to meet the same time cap would strengthen the target.

## Source

Liyu Chen, Andrea Tirinzoni, Matteo Pirotta, Alessandro Lazaric · [Reaching Goals is Hard: Settling the Sample Complexity of the Stochastic Shortest Path](<https://proceedings.mlr.press/v201/chen23a/chen23a.pdf#page=8>) · ALT · PMLR 201 · §3.3 · following Theorem 6, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrl.vercel.app/results#frl-012) · [All questions](../../../README.md)

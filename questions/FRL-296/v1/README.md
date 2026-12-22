# Is exact volumetric Borda policy selection NP-hard?

FRL-296 · Revision 1 · Conjecture · Posed May 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-296.html)

Planning › Ordinal policy aggregation · Known multi-objective MDP · Borda optimality

Several people can rank policies differently even within a shared environment. The volumetric Borda rule selects a policy by adding up how highly each person's reward ranks it among all feasible occupancy vectors.

## Formulation

Take finite state and action sets, a known rational transition kernel P and n agents with bounded rational rewards R_i(s,a). Let O be the polytope in Definition 2 or 7. In the discounted case, the discount γ in (0,1) and initial law μ are rational. Nonnegative x satisfies ∑_a x(s,a) = (1−γ)μ(s)+γ∑_{u,a}P(s|u,a)x(u,a). In the average-reward case, O is the stationary-flow polytope of Definition 2, defined by these equations at γ=1 together with ∑_{s,a}x(s,a)=1. Write J_i(x)=∑_{s,a}x(s,a)R_i(s,a). Let F_i(v) be the volume of {y in O with J_i(y) ≤ v} divided by the volume of O, measured relative to the affine hull of O.

$$
\max_{x\in O}\sum_{i=1}^{n}F_i(J_i(x))\ge b
$$

The authors conjecture that maximizing the Borda objective is computationally hard. As an editorial decision formulation, the input consists of the explicit rational data and a rational threshold b. Is deciding the displayed inequality NP-hard? The separate question of optimization with access to exact volume values uses a stronger computational model, which the source adopts for some algorithms.

## What the evidence establishes

- **Alamdari et al. · Dec 2024** · [Theorem 5, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2024/file/7e670825a578392891ad40e93931b1e3-Paper-Conference.pdf#page=8>) — The adjacent approval-rule optimization is NP-hard when the required agent quantile exceeds 7/8, even with binary rewards and closed-form return distributions.
- **Alamdari et al. · Dec 2024** · [Theorem 6, with Theorem 2 (p. 7), p. 9](<https://proceedings.neurips.cc/paper_files/paper/2024/file/7e670825a578392891ad40e93931b1e3-Paper-Conference.pdf#page=9>) — A policy satisfying every agent's q-quantile condition is a q-approximation of the Borda optimum. The authors obtain a (1/e−ε) multiplicative approximation using their volume-oracle formulation.
- **Alamdari et al. · Dec 2024** · [Section 6, Borda count, p. 9](<https://proceedings.neurips.cc/paper_files/paper/2024/file/7e670825a578392891ad40e93931b1e3-Paper-Conference.pdf#page=9>) — A condition that an optimum lies on the concave part of every rank function permits convex optimization. A mixed-integer program separately optimizes ranks at rounded return levels.
- **Udell & Boyd · 15 May 2015** · [Section 5, Theorem 1 and Appendix B, p. 12](<https://web.stanford.edu/~udell/doc/max_sum_sigmoids.pdf#page=12>) — General maximization of sums of sigmoidal functions over convex sets is NP-hard. Here all rank functions arise from linear returns on one occupancy polytope, adding a shared geometric restriction.

The average-reward formulation concerns the stationary-flow polytope itself. Specifying occupancies achievable from a prescribed initial state in a multichain environment or voting over a supplied finite list would change the feasible alternatives.

## Source

Parand A. Alamdari, Soroush Ebadian, Ariel D. Procaccia · [Policy Aggregation](<https://proceedings.neurips.cc/paper_files/paper/2024/file/7e670825a578392891ad40e93931b1e3-Paper-Conference.pdf#page=8>) · NeurIPS 2024 · Section 6, Borda count, footnote 5, p. 8.

[Earlier dated author manuscript · May 2024, p. 8](<https://procaccia.info/wp-content/uploads/2024/05/policyaggregation.pdf#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-296) · [All questions](../../../README.md)

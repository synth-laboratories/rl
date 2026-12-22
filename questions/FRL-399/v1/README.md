# Is inverse-linear greedy-policy loss unavoidable in average-reward planning?

FRL-399 · Revision 1 · Open question · Posed Dec 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-399.html)

Planning › Value iteration · Weakly communicating MDP · Greedy policy loss

Value-iteration methods can make the average-reward Bellman residual decay inversely with the number of iterations. Can the policies they produce earn near-optimal reward substantially sooner, even on difficult instances?

## Formulation

Consider known finite weakly communicating MDPs with rewards r(s,a) in [0,1] and transition probabilities P(s′|s,a). Write ρ* for the constant optimal average reward and ρ^π(s) for the long-run expected average reward of stationary policy π from s. The Bellman operator T takes a vector v to the vector with entries max_a[r(s,a)+Σ_s′ P(s′|s,a)v(s′)]. Let D be the minimum sup norm of h over solutions Th=h+ρ*1, with D in (0,1]. Set V⁰=0 and require each Vⁱ to belong to the linear span of TVʲ−Vʲ for j from zero to i−1. Output any stationary deterministic policy πₖ that takes a maximizing action in TVᵏ at every state. The state and action counts may depend on k.

$$
\sup_{M:\,0<D\le1}\inf_{(V^i),\,\pi_k\in\mathrm{Greedy}(V^k)}\|\rho^*\mathbf1-\rho^{\pi_k}\|_\infty\ge \frac{c}{k+1}
$$

Does a universal c strictly positive exist such that for every sufficiently large k there is one MDP on which every allowable sequence of iterates and every greedy tie choice leaves policy loss at least c/(k+1)? The weakly communicating restriction, zero initialization, bias-distance normalization and quantifier order are editorial choices using the lower-bound model of Lee and Ryu. The matching residual lower bound already holds for single-action models.

## What the evidence establishes

- **Lee & Ryu · Apr 2025** · [Corollary 2, p. 7](<https://proceedings.iclr.cc/paper_files/paper/2025/file/510ad3018bbdc5b6e3b10646e2e35771-Paper-Conference.pdf#page=7>) — Anchored value iteration bounds actual greedy-policy loss by 8D/(k+1) in the weakly communicating setup with zero initialization.
- **Lee & Ryu · Apr 2025** · [Theorem 3 and Equation (1), p. 8](<https://proceedings.iclr.cc/paper_files/paper/2025/file/510ad3018bbdc5b6e3b10646e2e35771-Paper-Conference.pdf#page=8>) — For each k and dimension n≥k+2, a unichain single-action MDP gives an inverse-linear Bellman-residual lower bound for every sequence obeying the iterate-span condition. Its only policy is optimal.
- **Zurek & Chen · Dec 2025** · [Theorems 3.4–3.5, p. 7](<https://papers.nips.cc/paper_files/paper/2025/file/bd8284e53b6d177cbede82def77d4951-Paper-Conference.pdf#page=7>) — The two-phase method obtains inverse-linear Bellman error in general multichain MDPs. It also obtains inverse-linear policy loss, with different constants before and after a threshold on the iteration count.
- **Zurek & Chen · 1 Dec 2026** · [Theorem 5.2 and the following discussion, p. 9](<https://arxiv.org/pdf/2612.02786v1#page=9>) — Restarted Halpern iteration of action values yields geometric residual convergence and bounds greedy-policy error in terms of an additional Bellman conditioning parameter. That parameter is unbounded over the earlier lower-bound family, so the geometric guarantee is instance-specific.

A planner allowed arbitrary non-span-constrained value proposals or full policy-evaluation solves is a different computational model.

## Source

Matthew Zurek, Yudong Chen · [Faster Fixed-Point Methods for Multichain MDPs](<https://papers.nips.cc/paper_files/paper/2025/file/bd8284e53b6d177cbede82def77d4951-Paper-Conference.pdf#page=7>) · NeurIPS 2025 · Section 3.2, paragraph following Theorem 3.5, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-399) · [All questions](../../../README.md)

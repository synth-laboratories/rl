# Can multichain value iteration attain inverse-linear policy loss at every budget?

FRL-457 · Revision 1 · Open question · Posed Dec 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-457.html)

Planning › Average-reward planning · Finite multichain MDP · Greedy policy loss

In average-reward planning with several recurrent classes, an algorithm must both reach a good class and optimize behavior within it. Small Bellman residuals are achievable quickly, but performance guarantees for the policy can depend on how hard it is to navigate between classes.

## Formulation

Consider a finite MDP with unknown stochastic transition rows Psa and deterministic rewards r(s,a) in [0,1]. Let ρ* be its statewise optimal long-run expected gain and ρ^π the corresponding gain of stationary policy π. Write (Tv)(s)=max_a[r(s,a)+Psa v]. Let D be the minimum sup norm of h satisfying Th=h+ρ* such that every state has a maximizing action with Psaρ*=ρ*(s). Start at V⁰=0. The planner knows the dimensions and budget k. Its only instance access is an oracle returning TVⁱ and the maximizing action sets at each queried Vⁱ. For i≥1, Vⁱ belongs to the linear span of TVʲ−Vʲ, 0≤j≤i−1. The coefficients depend only on past oracle replies and the known inputs. After k backups and a final query at Vᵏ, output a deterministic stationary greedy policy πₖ, with ties chosen by the planner. State and action counts may grow with k.

$$
\|\rho^*-\rho^{\pi_k}\|_\infty\le \frac{C D}{k+1}
$$

Does one deterministic method and a universal constant C achieve this bound for all finite MDPs with D in (0,1] and all k≥1, with no additional dependence on gain gaps or navigation times? The oracle, span restriction, prescribed initialization, tie-selection convention and normalization specify an editorial upper-bound version of the authors’ question about whether policy loss can match residual convergence outside the large-budget regime.

## What the evidence establishes

- **Lee & Ryu · Apr 2025** · [Corollary 2 and Theorem 2, p. 7](<https://proceedings.iclr.cc/paper_files/paper/2025/file/510ad3018bbdc5b6e3b10646e2e35771-Paper-Conference.pdf#page=7>) — Anchored iteration bounds greedy-policy loss by 8D/(k+1) when every policy preserves the optimal gain under its transition matrix, including weakly communicating and unichain MDPs. The general multichain estimate has an additional gain-gap dependence and a large-budget regime.
- **Zurek & Chen · Dec 2025** · [Theorems 3.4–3.5, p. 7](<https://papers.nips.cc/paper_files/paper/2025/file/bd8284e53b6d177cbede82def77d4951-Paper-Conference.pdf#page=7>) — Two stages of Bellman iteration attain residual O(D/n) using O(n) backups, but the all-budget policy-loss bound is O((1+Tdrop)D/n), where Tdrop measures navigation difficulty. The O(D/n) policy-loss estimate holds once n reaches a gain-gap-dependent threshold.
- **Wang & Atia · 10 Nov 2026** · [Theorem 6.1, p. 9](<https://arxiv.org/pdf/2609.28792v2#page=9>) — A related robust formulation, including ordinary MDPs as singleton uncertainty sets, gives eventual exact policy optimality under finite Bellman solvability, at an instance-dependent budget.
- **Zurek & Chen · 1 Dec 2026** · [Theorem 5.2 and discussion, p. 9](<https://arxiv.org/pdf/2612.02786v1#page=9>) — Restarting Halpern iteration attains geometric residual and greedy-policy guarantees in weakly communicating MDPs, with an instance-specific Bellman condition number κ that may be arbitrarily large.

Policy evaluation using explicit transition tables or proposals outside the Bellman-residual span are different planning models.

## Source

Matthew Zurek, Yudong Chen · [Faster Fixed-Point Methods for Multichain MDPs](<https://papers.nips.cc/paper_files/paper/2025/file/bd8284e53b6d177cbede82def77d4951-Paper-Conference.pdf#page=7>) · NeurIPS 2025 · Section 3.2, last open question following Theorem 3.5, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-457) · [All questions](../../../README.md)

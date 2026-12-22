# Can one continuing trajectory match simulator sample complexity with unrestricted transitions?

FRL-285 · Revision 1 · Open question · Posed 14 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-285.html)

Exploration › Online policy identification · Continuing communicating MDP · Transition budget

A simulator can sample directly from any state and action. A continuing learner has to navigate to each place it wants to sample, and the best known bound can spend extra time on that setup when actions have many possible outcomes.

## Formulation

Consider a finite communicating Markov decision process with at most S states and A actions per state. The learner knows the state and action labels, the instance’s rational reward table in [0,1], and rational accuracy ε and failure probability δ. It observes states and chooses actions adaptively on one trajectory from any initial state. It has no resets or simulator. Transitions are unknown. The controlled diameter is the maximum, over ordered state pairs, of the minimum expected hitting time. Its upper bound D is only used in analysis. The learner stops at time τ and returns a deterministic stationary policy. On every instance, with probability at least 1−δ, it must stop within a common deterministic budget and achieve expected long-run average reward within ε of optimal from every starting state.

$$
\tau\le\widetilde O\!\left(\frac{SAD}{\epsilon^2}\right)\qquad\left(\epsilon^2\min\{S,D\}>1\right).
$$

Can the displayed step budget hold for unrestricted transition support in the accuracy regime left open by Corollary 2? Require S ≥ 12, A ≥ 3, ε in (0,1/32], δ in (0,1/16] and D ≥ max{32,8(h+1)}, where h is the ceiling of the base-(A−1) logarithm of ⌊S/3⌋. The budget is uniform over all such instances, including all supplied reward tables.

## What the evidence establishes

- **Wang · 14 Oct 2026** · [Corollary 2, with Theorem 1 on p. 3, p. 4](<https://arxiv.org/pdf/2610.20486v1#page=4>) — Continuing access achieves the simulator rate when each state-action pair has at most two possible successors, or when ε² min{S,D} ≤ 1 even with unrestricted support. The unrestricted upper bound includes an initial learning cost that can dominate outside this accuracy regime.
- **Wang · 14 Oct 2026** · [Theorem D.1, p. 34](<https://arxiv.org/pdf/2610.20486v1#page=34>) — A lower bound at the target scale holds for a class of communicating models even with adaptive independent queries to any state and action. All members of the hard family share a single known reward table and each pair has at most two possible successors.
- **Tuynman et al. · Dec 2024** · [Theorem 4, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2024/file/c6b2921f24f82dc05cda53bbe50bab90-Paper-Conference.pdf#page=8>) — Online-DFE works without a diameter input. Its leading inverse-square accuracy term is quadratic in diameter, and it has a separate preparation cost.
- **Zurek & Chen · 14 Nov 2026** · [Theorem 4.3, p. 7](<https://arxiv.org/pdf/2611.19566v1#page=7>) — A planner that solves the empirical average-reward MDP attains the linear-diameter rate from independent samples, equally many at each state and action. It needs no diameter input for planning at a supplied sample size.

The budget counts every transition, and a continuing learner receives no transition support or mixing information.

## Source

Tongxi Wang · [Average-Reward Policy Identification from a Single Continuing Trajectory](<https://arxiv.org/pdf/2610.20486v1#page=4>) · arXiv 2610.20486v1 · Section 3.2, immediately after Corollary 2, p. 4.

[Broader original question · May 2024 preprint, p. 10](<https://arxiv.org/pdf/2405.17108v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-285) · [All questions](../../../README.md)

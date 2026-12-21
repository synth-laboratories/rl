# Can efficient value-based imitation learn a stationary policy?

FRL-164 · Revision 1 · Open question · Posed 31 Jul 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-164.html)

Imitation learning › Value-based imitation · Discounted MDPs · Queries and computation

The expert’s value function can guide imitation even when its policy is hard to represent. The known discounted method produces a stationary policy by maintaining a weight for every candidate value function.

## Formulation

Consider a finite infinite-horizon MDP with unknown dynamics, hidden rewards in [0,1], discount γ∈[0,1) and resets from a fixed initial law. During its own rollouts, the learner can request independent action draws from a stationary, possibly suboptimal expert π_E at visited states. A finite class Q with at least two members contains the expert’s discounted action-value function. Every member is bounded in absolute value by 1/(1−γ). The learner has pointwise evaluation and an oracle maximizing finite signed weighted sums of evaluations over Q. It returns one policy that gives a fixed action distribution at each state and acts without expert access. Write J_γ for the expected discounted reward sum multiplied by 1−γ.

$$
\mathbb E[J_\gamma(\pi_E)-J_\gamma(\widehat\pi)]\le\varepsilon,\quad N=\widetilde O\!\left(\frac{\log|\mathcal Q|}{(1-\gamma)^2\varepsilon^2}\right)
$$

Can one learner attain the expected gap using at most N expert queries and N rollouts in expectation, with O(N/(1−γ)) expected transitions? An ordinary rollout stopped at an independent geometric time yields a discounted occupancy sample. The benchmark requires expected computation and oracle calls polynomial in the action count, log class size, 1/ε and 1/(1−γ), including polynomial work to sample the output policy at a newly observed state. The oracle interface and the sample rate up to logarithms specify the authors’ broader computational question.

## What the evidence establishes

- **Viano et al. · 13 Nov 2026** · [Appendix I.3, Algorithm 5 and Theorem I.2, p. 67](<https://arxiv.org/pdf/2607.29617v2#page=67>) — Discounted Q-OVI gives the benchmark expected return and sample rate. At the end of training it selects one stationary iterate and deploys that policy. Training updates a weight for every candidate value function.
- **Viano et al. · 13 Nov 2026** · [Theorem 3.1, p. 5](<https://arxiv.org/pdf/2607.29617v2#page=5>) — Finite-horizon OVI uses empirical linear maximization under expert-value realizability. Its output can use a separate action rule for each stage.
- **Moulin et al. · Dec 2025** · [Theorem 1, with Assumption 1 on p. 4, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2025/file/e8aafe8b2b771540af5ee68c531b4fa9-Paper-Conference.pdf#page=6>) — Linear SPOIL matches the expert with a stationary policy learned from offline expert data. A known linear representation must contain the values of every policy in its specified softmax class.

The benchmark uses rollouts from the fixed initial law and expert action labels at visited states, with stationarity on the original state space.

## Source

Luca Viano, Antoine Moulin, Audrey Huang, Volkan Cevher, Philip Amortila, Dylan J. Foster · [When Does On-Policy Interaction Help? Representational Tradeoffs in Value-Based Imitation Learning](<https://arxiv.org/pdf/2607.29617v2#page=6>) · arXiv 2607.29617v2 · Section 3.1, final paragraph before Section 3.2, with Appendix I.3, p. 6.

[Original stationary-policy question · July 2026 preprint, p. 6](<https://arxiv.org/pdf/2607.29617v1#page=6>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-164) · [All questions](../../../README.md)

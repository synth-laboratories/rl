# Can one batch of trajectory comparisons avoid the extra dimension cost?

FRL-119 · Revision 1 · Open question · Posed Dec 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-119.html)

Learning theory › Trajectory comparison efficiency · Single batch of labels · Final policy value gap

An agent can record all its practice runs before asking anyone to compare them. Can it cut the number of comparisons needed to learn a good policy while using the same planning access?

## Formulation

Consider an infinite-horizon discounted MDP with unknown dynamics, a common initial law, and known continuous d-dimensional features φ(s,a) bounded in norm by L. The reward is θᵀφ(s,a) with unknown ‖θ‖₂≤B. A comparison favors trajectory τ over τ′ with probability σ(θᵀ(Φ(τ)−Φ(τ′))), where Φ is the discounted feature sum and σ is the sigmoid. Let κ be the largest inverse sigmoid slope over admissible reward differences. The learner collects T pairs of rollouts under chosen stationary policies before receiving any labels, requests at most one comparison per pair in a single batch, and has a polynomial-time PAC planning oracle for any supplied linear surrogate reward and requested accuracy and confidence.

$$
V^*_{\theta}-V^{\widehat\pi}_{\theta}\;\le\;\widetilde O\!\left(d\sqrt{\kappa/T}\right)\quad\text{with probability }1-\delta
$$

Can a randomized exploration method with polynomial overhead and oracle use attain this guarantee for every T and confidence δ in (0,1)? T counts pairs of rollouts available for comparisons. The planning oracle’s separate environment interaction cost is outside T, as in Theorem 3.5.

## What the evidence establishes

- **Schlaginhaufen et al. · Dec 2025** · [Theorem 3.5 and Algorithm 2 on p. 5, p. 6](<https://papers.neurips.cc/paper_files/paper/2025/file/11f3fe998aed32d771dd4a4a25d3dd57-Paper-Conference.pdf#page=6>) — Randomized exploration followed by a single batch of labels yields a final value gap of order √(κd³/T), up to logarithms, under the PAC RL oracle assumption.
- **Das et al. · 7 Jun 2025** · [Theorem 3, p. 9](<https://arxiv.org/pdf/2402.10500v3#page=9>) — Active selection of contexts and action pairs achieves the target dimension dependence for contextual linear comparisons. It can select queries directly without producing trajectories by controlling an MDP.
- **Zhan et al. · 17 Apr 2024** · [Theorem 1 and query comparison on p. 9, p. 8](<https://arxiv.org/pdf/2305.18505v3#page=8>) — For finite-horizon MDPs, a stronger reward-free dynamics-learning oracle and a nonlinear search over policy pairs yield quadratic dependence on feature dimension in the comparison count, with a κ² factor.
- **Abeille et al. · 3 Jun 2026** · [Theorem 4.1, p. 6](<https://arxiv.org/pdf/2502.08870v2#page=6>) — Randomized exploration attains the optimal feature dependence for cumulative regret in scalar-feedback linear bandits when the square of the action-set support function is smooth and strongly convex.

A planner that can directly maximize a nonlinear uncertainty score over policy pairs has stronger access than the oracle for a supplied linear reward.

## Source

Andreas Schlaginhaufen, Reda Ouhamma, Maryam Kamgarpour · [Efficient Preference-Based Reinforcement Learning: Randomized Exploration Meets Experimental Design](<https://papers.neurips.cc/paper_files/paper/2025/file/11f3fe998aed32d771dd4a4a25d3dd57-Paper-Conference.pdf#page=6>) · NeurIPS 2025 · Section 3.2.2, footnote 4 after Theorem 3.5, p. 6.

[Earliest dated exact formulation located · arXiv v2, footnote 4, p. 6](<https://arxiv.org/pdf/2506.09508v2#page=6>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-119) · [All questions](../../../README.md)

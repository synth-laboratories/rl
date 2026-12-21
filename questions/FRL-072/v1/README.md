# Can independent players learn a strict equilibrium at the optimal rate?

FRL-072 · Revision 1 · Open question · Posed 24 Feb 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-072.html)

Learning theory › Uncoupled game learning · Private payoff feedback · Identification rounds

Two players can learn a stable pair of actions by playing the game. How many rounds do they need when each sees only their own move and payoff?

## Formulation

An unknown n-by-m zero-sum payoff matrix M has a strict pure equilibrium (i*, j*) of value v. The row player maximizes and the column player minimizes. Put Δᵢ=v−M(i,j*) for i≠i* and Δ′ⱼ=M(i*,j)−v for j≠j*. In each round the simultaneous moves (i,j) give a fresh payoff in [−1,1] of conditional mean M(i,j), with opposite signs. Each learner uses its own action set, local actions and payoffs, private randomness, and the public clock, T and δ. There is no prior joint-action protocol, shared randomness or opponent-side input. Each learner must guarantee sublinear expected external regret at the supplied horizon T uniformly over nonanticipating opponents. In self-play, each reports its own equilibrium action after T rounds.

$$
T=\widetilde O\!\left(\Bigl[\sum_{i\ne i^*}\Delta_i^{-2}+\sum_{j\ne j^*}(\Delta'_j)^{-2}\Bigr]\log(1/\delta)\right)
$$

Can the reports be jointly correct with probability at least 1−δ for every supplied budget T above this instance-dependent threshold? The learners do not know the gaps or the equilibrium. The common fixed budget and bounded payoff model specify a version of the authors’ strongly uncoupled question.

## What the evidence establishes

- **Ito et al. · Jun 2025** · [Theorem 8 and Section 4.3, pp. 10–11, p. 10](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/ito25a/ito25a.pdf#page=10>) — Tsallis-INF in self-play identifies the pair at constant confidence using the sum of inverse gaps divided by the smallest gap. Independent repetitions raise confidence given a suitable run length.
- **Maiti et al. · May 2024** · [Theorem 1, p. 3](<https://proceedings.mlr.press/v238/maiti24a/maiti24a.pdf#page=3>) — MidSearch and verification attain the sum of inverse squared gaps up to logarithms when one learner can directly sample a chosen row and column together.
- **Ito et al. · 6 Feb 2026** · [Section 2, Pure-Strategy Maximin Regret, p. 5](<https://arxiv.org/pdf/2602.06348v1#page=5>) — A related adversarial guarantee measures a single player’s cumulative payoff deficit against the best pure security value.

Direct choice of both actions lets one learner query any matrix entry and recover the established centralized benchmark.

## Source

Shinji Ito, Haipeng Luo, Taira Tsuchiya, Yue Wu · [Instance-Dependent Regret Bounds for Learning Two-Player Zero-Sum Games with Bandit Feedback](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/ito25a/ito25a.pdf#page=14>) · COLT 2025 · PMLR 291 · Section 6, final paragraph, p. 14.

[Original formulation · 24 February 2025 arXiv v1, p. 13](<https://arxiv.org/pdf/2502.17625v1#page=13>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-072) · [All questions](../../../README.md)

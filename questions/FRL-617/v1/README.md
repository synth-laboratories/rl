# Can an oracle-efficient offline RL algorithm achieve the O(N^(−1/2)) rate under Bellman-consistent pessimism?

FRL-617 · Revision 1 · Open question · Adapted from the formulation of 5 Feb 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-617.html)

Learning theory › Offline RL · Bellman-consistent pessimism · Oracle-efficient rate

Under general Bellman-complete function approximation with single-policy concentrability, intractable Bellman-consistent pessimism attains the minimax O(N^(−1/2)) rate, whereas oracle-efficient reductions such as PSPI and ATAC achieve only O(N^(−1/5)) or O(N^(−1/3)). Can any oracle-efficient algorithm reach O(N^(−1/2))?

## Formulation

Consider offline RL in a discounted MDP from N i.i.d. transitions sampled under an unknown behavior distribution μ, given a Bellman-complete value class F and policy class Π with bounded single-policy concentrability C_π for a comparator policy π. An oracle-efficient learner may make only polynomially many calls to standard supervised learning oracles (empirical risk minimization / no-regret online learning over F and Π) rather than solving non-convex constrained optimization over F.

$$
J(\pi)-J(\widehat{\pi})\;\le\; \widetilde{O}\!\left(\frac{\sqrt{C_\pi\log(|F||\Pi|/\delta)}}{(1-\gamma)^2\sqrt{N}}\right)\quad \text{via }\mathrm{poly}(N)\text{ ERM/no-regret oracle calls}.
$$

Does there exist an algorithm using polynomially many calls to standard supervised ERM or no-regret oracles over F and Π (and no extra function class such as density ratios) that matches the minimax O(N^(−1/2)) suboptimality rate under Bellman completeness and single-policy concentrability?

## What the evidence establishes

- **Xie et al. · 23 Oct 2023** · [Theorems 3.1 and 4.1, pp. 5–7, p. 6](<https://arxiv.org/pdf/2106.06926v6#page=6>) — Proves intractable Bellman-consistent pessimism achieves O(N^(−1/2)) while the oracle-efficient PSPI reduction achieves O(N^(−1/5)).
- **Cheng et al. · 5 Jul 2022** · [Theorem 4 and Section 4, pp. 5–7, p. 6](<https://arxiv.org/pdf/2202.02446v2#page=6>) — Improves the oracle-efficient Stackelberg actor-critic rate (ATAC) to O(N^(−1/3)) under Bellman completeness, leaving O(N^(−1/2)) open.

The question concerns arbitrary oracle-efficient offline algorithms (not specifically fixed-parameter PSPI, whose N^(−1/2) failure is distinct). Algorithms requiring an additional realizable density-ratio class or intractable global version-space minimization are excluded.

## Source

Ching-An Cheng, Tengyang Xie, Nan Jiang, Alekh Agarwal · [Adversarially Trained Actor Critic for Offline Reinforcement Learning](<https://arxiv.org/pdf/2202.02446v2#page=6>) · arXiv 2202.02446v2 · Section 4, p. 6, and Discussion.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-617) · [All questions](../../../README.md)

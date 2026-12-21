# Can learning from trajectory comparisons avoid the extra horizon cost?

FRL-201 · Revision 1 · Open question · Posed 23 May 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-201.html)

Learning theory › Trajectory comparison regret · Online linear-mixture RL · Horizon dependence

A learner observes two complete trajectories and one judgment comparing them. Current regret bounds grow with episode length even when the number of unknown model parameters stays fixed.

## Formulation

Use a horizon-H MDP with a fixed start and unknown time-homogeneous linear-mixture dynamics. For each state-action pair, weighting and summing the known d_P-dimensional successor features by any [0,1]-valued state function gives a vector of norm at most one. In each of K rounds the learner chooses two history-dependent policies, observes both independent rollouts and receives one Bernoulli comparison. The win probability is linear in known d_T-dimensional pair features and reverses to its complement if the pair is swapped. Use the norm bounds of Remarks 3.5 and 3.7. Let T(pi,pi') be the average win probability. Assume some pi* has T(pi*,pi) at least one half against every policy. Regret sums T(pi*,pi) minus one half over both policies in each round.

$$
\mathrm{Reg}(K)\le \widetilde O\!\left((d_P+d_T)\sqrt K\right)
$$

Can this bound hold with probability at least one minus delta uniformly over the stated class, with at most logarithmic dependence on H? Chen and colleagues conjecture that the extra square-root horizon factor can be improved. The displayed rate is the endpoint of their gap.

## What the evidence establishes

- **Chen et al. · Jul 2022** · [Corollary 4.2, p. 6](<https://proceedings.mlr.press/v162/chen22ag/chen22ag.pdf#page=6>) — Optimistic planning gives this dimension dependence with an additional square-root horizon factor on the transition term.
- **Chen et al. · Jul 2022** · [Corollary 4.6, p. 7](<https://proceedings.mlr.press/v162/chen22ag/chen22ag.pdf#page=7>) — The worst-case lower bound grows as the sum of the transition and comparison dimensions times the square root of the number of rounds.
- **Zhao et al. · Jul 2023** · [Corollary 3.4, p. 13](<https://proceedings.mlr.press/v195/zhao23a/zhao23a.pdf#page=13>) — Variance-adaptive learning attains horizon-free regret for homogeneous linear-mixture dynamics with scalar Markov rewards of bounded total return.
- **Mao et al. · Jul 2026** · [Theorem 4.1 and Proposition 4.2, p. 8](<https://raw.githubusercontent.com/mlresearch/v306/main/assets/mao26a/mao26a.pdf#page=8>) — A dual eluder dimension gives square-root round dependence for trajectory comparisons. Its linear MDP specialization still has polynomial horizon dependence and uses a known link on scalar returns.

The feedback is one comparison of two newly observed trajectories in an unknown linear-mixture MDP. Scalar rewards or a supplied transition kernel would change the learning problem.

## Source

Xiaoyu Chen, Han Zhong, Zhuoran Yang, Zhaoran Wang, Liwei Wang · [Human-in-the-loop: Provably Efficient Preference-based Reinforcement Learning with General Function Approximation](<https://proceedings.mlr.press/v162/chen22ag/chen22ag.pdf#page=8>) · ICML 2022 · Section 6, first open problem, referring to Corollaries 4.2 and 4.6, p. 8.

[Original formulation · arXiv v1, p. 8](<https://arxiv.org/pdf/2205.11140v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-201) · [All questions](../../../README.md)

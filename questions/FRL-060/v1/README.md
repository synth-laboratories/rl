# Can players learn an equilibrium by processing rewards as they arrive?

FRL-060 · Revision 1 · Open question · Posed 2 Dec 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-060.html)

Optimization › Multi-agent learning · Bounded feedback delays · Equilibrium gap

A late reward can make two players learn from the same visits in different orders. Does the natural update rule still lead to an equilibrium?

## Formulation

In a finite episodic general-sum Markov game, fix the start, deterministic stage rewards in [0,1], stochastic transitions and bounded delays in episodes for each player, stage, state and visit. Players see the current state and their own tagged rewards. Run Naive-MAVL from Appendix C.2 of the full paper. A delay d on episode k gives a reward at the end of episode k+d. Each player updates in arrival order. Supply the delay bound and fix the confidence parameter as K grows. After K episodes each player samples independently in Algorithm 6, giving joint output πᴷ. The coarse correlated equilibrium gap is the largest expected gain a player could obtain by committing to a unilateral deviation.

$$
\Pr\{\mathrm{CCEgap}(\pi^K)>\varepsilon\}\to 0\quad(K\to\infty)
$$

Does the probability of failing to reach an ε-coarse correlated equilibrium tend to zero for each such game, delay array and positive ε? Break simultaneous arrivals by visit order and use the initial policy when no earlier visit is available.

## What the evidence establishes

- **Zhang et al. · 16 May 2023** · [Appendix C.2, Algorithms 5–8, p. 17](<https://arxiv.org/pdf/2212.01441v2#page=17>) — Players process the rewards available to them and draw their own output indices. Local updates can therefore use different histories.
- **Zhang et al. · Jun 2023** · [Theorem 1, p. 7](<https://proceedings.mlr.press/v211/zhang23c/zhang23c.pdf#page=7>) — A different algorithm waits for a complete prefix of visits and coordinates output sampling. Its gap vanishes for bounded delays.
- **Zhang et al. · Jun 2023** · [Sections 6–7, p. 10](<https://proceedings.mlr.press/v211/zhang23c/zhang23c.pdf#page=10>) — The experiments compare the two procedures. The conclusion leaves convergence of the receipt-order method open.

The tie and empty-history rules specify conventions the pseudocode leaves implicit. The target concerns the returned policy, which can differ from the final training policy.

## Source

Yuyang Zhang, Runyu Zhang, Gen Li, Yuantao Gu, Na Li · [Multi-Agent Reinforcement Learning with Reward Delays](<https://arxiv.org/pdf/2212.01441v1#page=6>) · arXiv 2212.01441v1 · Section 3.1, last paragraph, p. 6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-060) · [All questions](../../../README.md)

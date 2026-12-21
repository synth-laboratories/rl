# Can an efficient learner match optimal regret with one score per episode?

FRL-084 · Revision 1 · Open question · Posed Jul 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-084.html)

Learning theory › Trajectory reward feedback · Online tabular MDP · Regret and time

A game can reveal every action and state and issue just one score at the end of a round. Policy elimination achieves the sharp leading regret rate from these scores and may track exponentially many policies.

## Formulation

Consider an episodic tabular MDP with S states, A actions and horizon H. Each episode starts from the same initial distribution μ. The unknown transition and reward laws are fixed across episodes and may vary across stages. The learner observes the visited states and actions plus the final sum of the H rewards. Conditional on the trajectory, rewards are drawn independently from the corresponding stage and state-action laws on [0,1]. Over K episodes, regret sums the gaps between the expected returns of the optimal and deployed policies under μ. Require probability at least 1−δ for each instance and each δ in (0,1).

$$
\mathrm{Regret}(K)\le \widetilde O\!\left(\sqrt{SAH^3K}\right)\quad\text{for }K\ge q(S,A,H,\log(1/\delta))
$$

Can an algorithm with total runtime polynomial in S, A, H, K and log(1/δ), including all planning, achieve this bound with uniform constants? Requiring a fixed polynomial q for when the bound starts is an editorial convention that allows lower-order terms.

## What the evidence establishes

- **Zhang et al. · Jul 2025** · [Theorem 5.6, p. 8](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/zhang25l/zhang25l.pdf#page=8>) — Policy elimination attains the stated leading regret rate with high probability. Its policy set can contain exponentially many members.
- **Efroni et al. · 4 Mar 2021** · [Theorem 5 and Section 5.3, p. 6](<https://arxiv.org/pdf/2008.06036v2#page=6>) — With time-homogeneous transitions and rewards, an efficient method based on randomized reward estimates has square-root episode regret with larger state and action factors.
- **Cassel et al. · 14 May 2024** · [Theorem 1, p. 4](<https://arxiv.org/pdf/2405.07637v2#page=4>) — An efficient algorithm for aggregate feedback in linear MDPs attains square-root episode regret with larger feature dimension and horizon factors.
- **Levy et al. · 17 Dec 2026** · [Theorem 6.1, p. 8](<https://arxiv.org/pdf/2611.36067v2#page=8>) — With adversarial episode costs and unknown transitions, an efficient tabular method attains high-probability regret of order H⁵⁄²√(SₗAK) up to logarithms, where Sₗ counts all state-stage pairs in the layered model. The horizon factor exceeds the target for stochastic rewards.

With known transitions or stepwise reward feedback, the learner has a different source of information.

## Source

Zihan Zhang, Yuxin Chen, Jason D. Lee, Simon S. Du, Ruosong Wang · [Minimax Optimal Regret Bound for Reinforcement Learning with Trajectory Feedback](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/zhang25l/zhang25l.pdf#page=2>) · ICML 2025 · Section 1, Computational efficiency, p. 2.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-084) · [All questions](../../../README.md)

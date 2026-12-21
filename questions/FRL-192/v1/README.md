# Can value iteration tolerate signed Bellman errors without replaying policies?

FRL-192 · Revision 1 · Open question · Posed 1 Jun 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-192.html)

Exploration › Replay and exploration · Episodic linear value approximation · Regret with signed error

Rerunning older policies can recreate their mix of states and actions with fresh data. Can least-squares value iteration tolerate the same approximation error using its collected exploration trajectories?

## Formulation

Use an episodic MDP of horizon H with finitely many actions, a common start distribution ρ and optimal values scaled to [0,1]. Observe one complete trajectory with step rewards per episode. Known stage features have dimension at most d and Euclidean norm at most one. For each fitting policy π and continuation sequence Q bounded by one in absolute value, let f be the stagewise population least-squares fit of the optimal Bellman backups of Q under π, using linear weights of norm at most one. Set Q at H+1 to zero. For every π, comparator policy π′ and such Q, the absolute value of the summed expected residual below is at most ν. The measure dₕ^{π′} is π′’s stage-h state-action distribution.

$$
\left|\sum_{h=1}^H\mathbb E_{d_h^{\pi\prime}}[f_{\pi,Q,h}(S_h,A_h)-(\mathcal T_hQ_{h+1})(S_h,A_h)]\right|\le\nu.
$$

Can an exploratory least-squares value iteration algorithm using this signed error condition attain cumulative regret of order H²d³ᐟ²√K + Kν up to logarithms with probability at least 1−δ after K episodes, without regenerating its regression data by running a mixture of earlier policies? This is the worst-case benchmark from Theorem 1. Regret counts all episodes and compares each policy’s expected return from ρ with optimal return.

## What the evidence establishes

- **Zanette & Wainwright · Jul 2022** · [Algorithm 2 and Theorem 1, p. 7](<https://proceedings.mlr.press/v162/zanette22a/zanette22a.pdf#page=7>) — S4Q-Learning controls regret under the signed transfer condition, counting its data-collection episodes. It regenerates regression data by sampling older policies with probabilities proportional to their recorded counts.
- **Zanette et al. · Jul 2020** · [Theorem 1 with Definition 1 on p. 3, p. 6](<https://proceedings.mlr.press/v119/zanette20a/zanette20a.pdf#page=6>) — ELEANOR obtains regret with a square-root episode term and a term linear in its misspecification parameter. It controls worst-case pointwise Bellman error for continuations in the linear function class.
- **Li & Yang · May 2024** · [Remark 5.5 on p. 7, Algorithm 6 and Assumption 5, p. 16](<https://proceedings.mlr.press/v238/li24m/li24m.pdf#page=16>) — Robust-LSVI reuses past trajectories and controls regret under occupancy moments of the magnitudes of reward and transition errors.
- **Agarwal et al. · Jul 2023** · [Theorem 4 and Appendix Assumption H.1 on p. 43, p. 10](<https://proceedings.mlr.press/v195/agarwal23b/agarwal23b.pdf#page=10>) — LSVI-UCB controls regret using a linear transition approximation whose total-variation error is small on average under every policy. This approximation controls error before averaging over an occupancy.

Stored trajectories may be reused indefinitely for regression. Policy replay refers to collecting a new regression batch by sampling and executing policies from the learner’s history.

## Source

Andrea Zanette, Martin J. Wainwright · [Stabilizing Q-learning with Linear Architectures for Provably Efficient Learning](<https://proceedings.mlr.press/v162/zanette22a/zanette22a.pdf#page=15>) · ICML 2022 · Appendix A.2, Future directions, p. 15.

[Original formulation · June 2022 preprint, p. 16](<https://arxiv.org/pdf/2206.00796v1#page=16>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-192) · [All questions](../../../README.md)

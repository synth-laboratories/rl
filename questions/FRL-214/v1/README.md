# Can DONQ-learning keep its expected regret rate with high probability?

FRL-214 · Revision 1 · Open question · Posed 13 Jan 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-214.html)

Learning theory › Average-reward game learning · Continuing zero-sum game · High-probability regret

A longer artificial discount horizon improves the expected regret of Nash Q-learning. Does it deliver the same rate with high probability against an adaptive opponent?

## Formulation

Take a finite two-player zero-sum stochastic game with S states, action counts A and B, unknown transitions and deterministic rewards r in [0,1] to the learner. Play one continuing trajectory from any initial state. Both players see the current state and move simultaneously. After each move the learner observes the opponent’s action, its reward and the next state. For each stationary minimizer policy and each ordered state pair, the maximizer can reach the target state in expected time at most a known D. Give DONQ-learning Algorithm 1 the number T of steps, horizon H=T^{1/3}, artificial discount 1−1/H and confidence input δ/3. Let J* be the continuing game’s state-independent minimax gain.

$$
\Pr\!\left(TJ^*-\sum_{t=1}^T r(s_t,a_t,b_t)\le\widetilde O_{S,A,B,D}(T^{2/3})\right)\ge1-\delta
$$

Can this horizon give the two-thirds exponent with confidence 1−δ for every initial state and every history-dependent opponent that chooses before seeing the learner’s current sampled action? The bound is uniform over games with the stated dimensions and diameter and may hide logarithms of T and 1/δ.

## What the evidence establishes

- **Cravic et al. · May 2023** · [Theorem 2, and Theorem 3 and Corollaries 1–2 on p. 6, p. 5](<https://www.southampton.ac.uk/~eg/AAMAS2023/pdfs/p1230.pdf#page=5>) — At H=T^{1/3}, the expected regret bound scales as T^{2/3} and the high-probability bound as T^{5/6}, up to logarithms. Retuning to H of order T^{1/4} improves the high-probability bound to T^{3/4}.
- **Wei et al. · Dec 2017** · [Assumptions 1–2 and Theorems 3.1–3.2, p. 4](<https://papers.neurips.cc/paper/7084-online-reinforcement-learning-in-stochastic-games.pdf#page=4>) — A model-based upper-confidence method has a high-probability T^{2/3} rate under the learner's communicating condition. It attains a square-root rate under a stronger diameter assumption on both players' policies.
- **Jahromi et al. · May 2024** · [Theorem 3.1, p. 5](<https://proceedings.mlr.press/v238/jafarnia-jahromi24a/jafarnia-jahromi24a.pdf#page=5>) — Posterior sampling reaches a square-root Bayesian regret rate against an arbitrary opponent when the learner knows the reward function and has a prior over transition models with bounded bias span.

A reset between episodes, a different update rule or an opponent whose actions remain hidden changes the problem.

## Source

Romain Cravic, Nicolas Gast, Bruno Gaujal · [Decentralized Model-Free Reinforcement Learning in Stochastic Games with Average-Reward Objective](<https://www.southampton.ac.uk/~eg/AAMAS2023/pdfs/p1230.pdf#page=8>) · AAMAS 2023 · Section 6, conclusion, printed p. 1237, p. 8.

[Original formulation · January 2023 preprint, p. 8](<https://arxiv.org/pdf/2301.05630v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-214) · [All questions](../../../README.md)

# How much can changing action sets cost a shared representation?

FRL-057 · Revision 1 · Conjecture · Posed 8 Feb 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-057.html)

Representation learning › Multitask bandits · Shared linear features · Total regret

Many tasks share a small set of useful features. If each task offers different actions at each round, must the learner pay for the full ambient dimension on every task?

## Formulation

In each of T rounds, see all M action sets, choose one vector per task, then observe the M payoffs. Each mean is the inner product of the action with a fixed task vector in dimension d. The matrix of task vectors has rank at most k. All action and task vectors have norm at most one. For this reading of Assumption 2, use independent, centered, 1-sub-Gaussian task noises conditional on the past and current choices. Allow arbitrary menus revealed before the choices, with no diversity promise. Sum the differences from the best available mean payoff over all tasks and rounds.

$$
\widetilde\Theta\bigl(M\sqrt{dkT}+d\sqrt{kMT}\bigr)
$$

Is this the minimax expected total regret up to logarithms? The main gap occurs with many more tasks than dimensions. Take k ≤ min(d,M), d ≤ T and T large enough to avoid the trivial order MT cap.

## What the evidence establishes

- **Hu et al. · Jul 2021** · [Theorem 1, p. 5](<https://proceedings.mlr.press/v139/hu21a/hu21a.pdf#page=5>) — A joint confidence set gives this upper rate with high probability.
- **Hu et al. · Jul 2021** · [Theorem 3 and Section 4.4, p. 6](<https://proceedings.mlr.press/v139/hu21a/hu21a.pdf#page=6>) — The reported lower bound has Mk√T in place of M√(dkT). The authors conjecture the upper bound is tight.
- **Yang et al. · 29 Mar 2022** · [Theorem 4.1, p. 6](<https://arxiv.org/pdf/2203.15664v1#page=6>) — The smaller rate is attainable with a common unit ball and additional structure on the task vectors.
- **Lin & Moothedath · 22 Sept 2026** · [Theorem 3.2, p. 5](<https://arxiv.org/pdf/2604.00531v2#page=5>) — RepUCB uses a fixed action set, initial exploration and additional spectral conditions.

A fixed, well-conditioned set of actions can expose every useful direction. Here each round may offer a different set of directions.

## Source

Jiachen Hu, Xiaoyu Chen, Chi Jin, Lihong Li, Liwei Wang · [Near-Optimal Representation Learning for Linear Bandits and Linear RL](<https://proceedings.mlr.press/v139/hu21a/hu21a.pdf#page=6>) · ICML 2021 · Section 4.4, after Theorem 3, p. 6.

[Original formulation · 2021 preprint, p. 9](<https://arxiv.org/pdf/2102.04132v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-057) · [All questions](../../../README.md)

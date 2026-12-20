# What is the price of an escape action?

FRL-007 · Revision 2 · Open question · Posed 10 Oct 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-007.html)

Planning › Stochastic shortest paths · Escape action · Transitions

An agent can end a costly trip instantly by paying a fixed price. How much does that option affect the cost of learning a good route?

## Formulation

A stochastic shortest-path problem has S non-goal states, A actions and unknown transitions. Ordinary costs are known and deterministic, between a positive c_min and one. The absorbing goal costs zero. One of the A actions in each non-goal state reaches the goal at known cost J, possibly above one. Episodes start at a specified state and end at the goal. There is no simulator or supplied upper bound on optimal hitting time.

$$
P(g\mid s,a^\dagger)=1,\quad c(s,a^\dagger)=J\quad(\forall s\ne g)
$$

With probability at least 1 − δ the learner must stop within its transition budget and return behavior within ε of the optimal proper stationary policy’s expected cost from the start. How does the budget scale with J beyond its leading term? Write B⋆ for the largest optimal cost across states and assume B⋆ ≥ 1.

## What the evidence establishes

- **Chen et al. · Feb 2023** · [Assumption 1 and Theorem 10, p. 11](<https://proceedings.mlr.press/v201/chen23a/chen23a.pdf#page=11>) — Without a supplied time bound the lower bound has a leading B⋆³SA log(1/δ)/(c_min ε²) term and an additional J/ε term. The hard family requires, among other conditions, 3B ≤ J ≤ (A − 1)^N/2 with N = min(⌊B⌋, S − 3) and B⋆ of order B. Theorem 10 also requires S ≥ 8, A ≥ 5, B ≥ max(2, (1 + log S / log(A − 1)) c_min), ε below 1/32 and δ below 1/(2e⁴).
- **Chen et al. · Feb 2023** · [Theorem 11, p. 13](<https://proceedings.mlr.press/v201/chen23a/chen23a.pdf#page=13>) — For positive c_min, the upper bound matches the leading term up to logs. Its additional term is of order B⋆ J⁴ S² A²/(c_min³ ε), up to logs.
- **Chen et al. · 10 Oct 2022** · [Theorem 11 and §7, p. 13](<https://arxiv.org/pdf/2210.04946v1#page=13>) — The preprint already asks about the extra cost of escaping. Allowing zero ordinary costs is a separate extension.

The guarantee counts transitions from actual trajectories. A learner may follow a finite-horizon rule and then escape. Allowing arbitrary queries or giving a time bound changes the comparison.

## Source

Liyu Chen, Andrea Tirinzoni, Matteo Pirotta, Alessandro Lazaric · [Reaching Goals is Hard: Settling the Sample Complexity of the Stochastic Shortest Path](<https://proceedings.mlr.press/v201/chen23a/chen23a.pdf#page=13>) · ALT · PMLR 201 · §§6–7 · Theorem 11 discussion, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-007) · [All questions](../../../README.md)

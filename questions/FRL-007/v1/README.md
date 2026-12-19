# What is the price of an escape action?

FRL-007 · Revision 1 · Open question · [FrontierRL](https://frontierrl.vercel.app/questions/frl-007.html)

Planning › Stochastic shortest paths · Escape action · Transitions

An agent can end a costly trip instantly by paying a fixed price. How much does that option affect the cost of learning a good route?

## Formulation

In stochastic shortest-path learning, episodes begin at a specified state. Ordinary costs have a positive lower bound. Every non-goal state has the same escape action that goes straight to the goal for a known cost J. The learner collects its own transitions with no generative model or supplied upper bound on optimal hitting time.

$$
P(g\mid s,a^\dagger)=1,\quad c(s,a^\dagger)=J\quad(\forall s\ne g)
$$

Determine the minimax transition budget. With probability at least 1 − δ, the learner must stop within budget and return a policy within ε of the optimal proper-policy cost from the specified start. What dependence on J is unavoidable in lower-order terms?

## What the evidence establishes

- **Chen et al. · 13 Feb 2023** · [Assumption 1 and Theorem 10, p. 11](<https://proceedings.mlr.press/v201/chen23a/chen23a.pdf#page=11>) — The lower bound includes an additive J/ε term over its stated parameter regime.
- **Chen et al. · 13 Feb 2023** · [Theorem 11, p. 13](<https://proceedings.mlr.press/v201/chen23a/chen23a.pdf#page=13>) — The positive-cost algorithm matches the leading rate in its regime. Its second term depends on the fourth power of J.

Ending an episode does not give a way to visit arbitrary state-action pairs. Identification from actual trajectories and identification using a generative model have different costs.

## Source

Liyu Chen, Andrea Tirinzoni, Matteo Pirotta, Alessandro Lazaric · [Reaching Goals is Hard: Settling the Sample Complexity of the Stochastic Shortest Path](<https://proceedings.mlr.press/v201/chen23a/chen23a.pdf#page=13>) · ALT · PMLR 201 · §§6–7 · Theorem 11 discussion, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrl.vercel.app/results#frl-007) · [All questions](../../../README.md)

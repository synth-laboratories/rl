# Does gated Howard always finish in polynomially many updates?

FRL-237 · Revision 1 · Open question · Posed 12 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-237.html)

Planning › Policy iteration · Deterministic discounted planning · Worst-case policy updates

Howard policy iteration can try to improve every state at once. A test on the new cycles gives a worst-case bound when all actions share one discount. Does it also work when discounts vary by action?

## Formulation

Take a deterministic MDP with n states and m state-action pairs. Each action a at state s has a rational reward r, a successor t and a rational discount γ(a) in [0,1). From any deterministic stationary policy π, evaluate its values v exactly. Fix state and action orders for ties. The gain of a is r+γ(a)v(t)−v(s). Form the full greedy candidate by switching every improvable state to its largest-gain action. Accept if it creates no new cycle or if the gains of switched actions on new cycles sum to at least the largest single gain anywhere. Identify cycles by their action sets, even for parallel actions. Otherwise switch only the action with largest gain. Stop when no positive gain remains.

$$
N_{\mathrm{GH}_1}(M,\pi_0)\le\operatorname{poly}(n,m)
$$

Is the number of updates uniformly polynomial in n and m over all starting policies, rational rewards and action discounts? The threshold is fixed at one, the value used in the authors’ main experiments. Exact policy evaluation and computation of each gate already take polynomial work per update.

## What the evidence establishes

- **Qiao et al. · 12 Dec 2026** · [Theorem 5.2, p. 5](<https://arxiv.org/pdf/2612.19503v1#page=5>) — With a common discount and threshold one, gated Howard needs at most order n³m² log² n iterations, independently of the discount.
- **Qiao et al. · 12 Dec 2026** · [Theorem 4.4, p. 3](<https://arxiv.org/pdf/2612.19503v1#page=3>) — An anchored rule requiring every new cycle to contain the largest-gain state has a strongly polynomial bound even with action-dependent discounts. Its test can reject updates the summed-gain test accepts.
- **Zhong & Ye · 25 Nov 2026** · [Theorems 2.1–2.3, p. 3](<https://arxiv.org/pdf/2609.40147v3#page=3>) — Ordinary Howard updates can take exponentially many iterations even with a uniform discount and two actions per state. A superpolynomial lower bound persists with bounded integer rewards.
- **Qiao et al. · 12 Dec 2026** · [Proposition G.2, with Corollary G.3 on p. 16, p. 15](<https://arxiv.org/pdf/2612.19503v1#page=15>) — Every admissible run has an iteration bound proportional to the number of simple cycles of the full transition graph, up to polynomial factors. The graph can contain exponentially many such cycles.

The bound concerns the specified summed-gain update in a deterministic model. An exact optimizer can solve the same MDP while taking a different sequence of updates.

## Source

Xinyu Qiao, Jia Xu, Xue Wang, Tao Yao · [Strongly Polynomial Multi-Switch Policy Iteration via Cycle Gating](<https://arxiv.org/pdf/2612.19503v1#page=6>) · arXiv 2612.19503v1 · Table 1, gated Howard row, with Definition 5.1 on p. 5, p. 6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-237) · [All questions](../../../README.md)

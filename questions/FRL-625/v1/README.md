# Can online nonstochastic control of an unknown linear system with purely adversarial disturbances achieve square-root policy regret?

FRL-625 · Revision 1 · Open question · Adapted from the formulation of 25 Jan 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-625.html)

Optimization › Nonstochastic control · Unknown partially observed LTI · Adversarial policy regret

Disturbance-response control achieves square-root policy regret when the linear dynamical system is known or when disturbances carry isotropic stochastic excitation. With unknown dynamics, purely adversarial bounded noise, and general convex costs, the best bound remains T^(2/3). Can square-root regret be achieved?

## Formulation

Consider a discrete-time partially observed linear time-invariant system x_{t+1} = A x_t + B u_t + w_t, y_t = C x_t + e_t over T rounds, where the open-loop stable (or stabilized) matrices (A, B, C) are unknown and the disturbances w_t, e_t are bounded and chosen by an oblivious adversary without stochastic excitation. After observing y_t and playing u_t, the learner suffers an adversarially chosen convex Lipschitz cost c_t(y_t, u_t). Policy regret compares total cost against the best stabilizing linear dynamic controller π in Π_LDC.

$$
\mathrm{Reg}_T := \sum_{t=1}^{T} c_t(y_t, u_t) - \min_{\pi \in \Pi_{\mathrm{LDC}}} \sum_{t=1}^{T} c_t(y_t^\pi, u_t^\pi) \le \widetilde{O}\bigl(\operatorname{poly}(d_x, d_u, d_y)\sqrt{T}\bigr).
$$

Does there exist an online control algorithm for unknown LTI systems under purely adversarial bounded disturbances and general convex Lipschitz costs that guarantees Õ(poly(d) √T) policy regret, or is Ω(T^(2/3)) an information-theoretic lower bound?

## What the evidence establishes

- **Simchowitz et al. · 25 Jan 2020** · [Theorems 2, 3, and 5, pp. 9–11, p. 10](<https://arxiv.org/pdf/2001.09254v1#page=10>) — Proves Õ(√T) regret for known systems or unknown systems with semi-adversarial stochastic excitation, but only Õ(T^(2/3)) when both dynamics are unknown and disturbances are purely adversarial.
- **Hazan & Singh · 17 Nov 2022** · [Chapter 4 and Online Nonstochastic Control overview, pp. 9 and 57–58, p. 58](<https://arxiv.org/pdf/2211.09619v1#page=58>) — Synthesizes disturbance-response control and black-box system identification for unknown systems, where explore-then-commit identification limits adversarial convex-cost regret to T^(2/3).

Adding independent stochastic excitation (semi-adversarial noise) or assuming known system matrices already yields Õ(√T) regret and is excluded. Costs are general convex and Lipschitz, not restricted to strongly convex quadratics.

## Source

Max Simchowitz, Karan Singh, Elad Hazan · [Improper Learning for Non-Stochastic Control](<https://arxiv.org/pdf/2001.09254v1#page=10>) · arXiv 2001.09254v1 · Section 4.1, Theorem 3 vs. Theorem 5, pp. 10–11, and Section 6, p. 23.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-625) · [All questions](../../../README.md)

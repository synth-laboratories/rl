# Does uncoupled single-timescale policy gradient descent-ascent converge globally to the Nash equilibrium in zero-sum LQ dynamic games?

FRL-626 · Revision 1 · Open question · Adapted from the formulation of 31 May 2019 · [FrontierRL](https://frontierrltheory.com/questions/frl-626.html)

Optimization › Zero-sum dynamic games · Infinite-horizon LQ feedback · Global last-iterate stability

Nested or two-timescale policy optimization converges globally to the Nash equilibrium of an infinite-horizon zero-sum linear-quadratic dynamic game. Can uncoupled single-timescale gradient descent-ascent remain stabilizing and converge globally from any feasible initialization?

## Formulation

Consider the infinite-horizon discrete-time zero-sum linear-quadratic game x_{t+1} = A x_t + B u_t + C v_t with positive-definite initial state covariance Σ_0 and linear state-feedback policies u_t = −K x_t, v_t = −L x_t minimizing and maximizing C(K, L) = E[∑_{t=0}^∞ (x_t^T Q x_t + u_t^T R_u u_t − v_t^T R_v v_t)] with Q, R_u, R_v positive definite. Assume a unique stabilizing saddle-point Nash equilibrium (K^*, L^*) in the open stabilizing set K_stab = {(K, L) : ρ(A − B K − C L) less than 1}. Uncoupled single-timescale policy GDA updates K_{t+1} = K_t − η ∇_K C(K_t, L_t) and L_{t+1} = L_t + η ∇_L C(K_t, L_t) using one shared step size η.

$$
(K_t, L_t) \in \mathcal{K}_{\mathrm{stab}}\ \forall t \ge 0,\qquad \lim_{t\to\infty}(K_t, L_t) = (K^*, L^*).
$$

Does there exist a problem-dependent single-timescale step-size schedule η such that simultaneous (or alternating) uncoupled policy GDA initialized at any stabilizing pair with finite worst-case inner cost stays inside K_stab and exhibits global last-iterate convergence to (K^*, L^*), or do well-posed zero-sum LQ games admit finite-time destabilization or persistent limit cycles for all η?

## What the evidence establishes

- **Zhang et al. · 31 May 2019** · [Theorems 5.2 and 5.3, pp. 10–11, p. 10](<https://arxiv.org/pdf/1906.00729v1#page=10>) — Proves global convergence and local linear rate for nested-loop policy gradient and natural policy gradient in zero-sum LQ games, relying on solving the inner maximization at each outer step.
- **Lin et al. · Jan 2025** · [Theorem 17 and Remark 18, p. 11, p. 11](<https://jmlr.org/papers/volume26/22-0863/22-0863.pdf#page=11>) — Analyzes two-timescale gradient descent-ascent for smooth nonconvex-concave minimax problems, highlighting the timescale separation required without special hidden convexity.

Nested inner-loop maximization, strict two-timescale step-size ratios going to zero, and entropy-regularized finite-horizon variants are excluded. The question concerns unregularized infinite-horizon linear feedback over the nonconvex stabilizing domain.

## Source

Kaiqing Zhang, Zhuoran Yang, Tamer Başar · [Policy Optimization Provably Converges to Nash Equilibria in Zero-Sum Linear Quadratic Games](<https://arxiv.org/pdf/1906.00729v1#page=10>) · arXiv 1906.00729v1 · Section 5, Theorems 5.2–5.3, pp. 10–11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-626) · [All questions](../../../README.md)

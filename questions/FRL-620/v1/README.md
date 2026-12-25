# Does direct policy gradient converge globally on the noisy dynamic output-feedback LQG landscape?

FRL-620 · Revision 1 · Open question · Adapted from the formulation of 8 Feb 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-620.html)

Optimization › Output-feedback control · LQG policy landscape · Global convergence and rate

For fully observed LQR, policy gradient converges globally at a linear rate via gradient dominance. For noisy dynamic output-feedback LQG, every minimal stationary point is globally optimal, yet gradient dominance fails and non-minimal degenerate saddles exist. Does direct policy gradient converge globally?

## Formulation

Consider a controllable and observable discrete- or continuous-time Linear Quadratic Gaussian (LQG) system xₜ₊₁ = A xₜ + B uₜ + wₜ, yₜ = C xₜ + vₜ with positive-definite noise covariances W, V and quadratic cost matrices Q, R. Optimize over full-order dynamic output-feedback controllers K=(A_K, B_K, C_K) in the open stabilizing set C_n, minimizing the infinite-horizon LQG cost J(K) via direct gradient descent (or perturbed/Riemannian policy gradient) initialized at a stabilizing controller K₀ in C_n.

$$
K_{t+1}=K_t-\eta_t \nabla J(K_t),\qquad \lim_{t\to\infty} J(K_t)= J^\star_{\mathrm{LQG}}.
$$

Establish whether direct policy gradient (or a simple perturbed first-order policy-gradient method initialized in the stabilizing set C_n) converges globally to the optimal LQG cost J⋆_LQG for every controllable, observable LQG instance—and if so, determine its non-asymptotic iteration complexity.

## What the evidence establishes

- **Fazel et al. · 23 Mar 2019** · [Theorem 7 and Section 3, pp. 4–7, p. 4](<https://arxiv.org/pdf/1801.05039v3#page=4>) — Proves global linear convergence of direct policy gradient on state-feedback LQR via gradient dominance.
- **Zheng et al. · 8 Feb 2021** · [Theorem 4.3, p. 20, Example 5, p. 23, and Section 5, p. 35, p. 35](<https://arxiv.org/pdf/2102.04393v1#page=35>) — Proves C_n has at most two diffeomorphic components and all controllable-observable stationary points are globally optimal, while exhibiting non-minimal strict saddles and leaving global convergence of direct gradient descent open.

The question concerns direct policy optimization in controller parameter space K=(A_K,B_K,C_K), not model-based Riccati separation or convex Youla/SLS reparameterization.

## Source

Yang Zheng, Yujie Tang, Na Li · [Analysis of the Optimization Landscape of Linear Quadratic Gaussian (LQG) Control](<https://arxiv.org/pdf/2102.04393v1#page=35>) · arXiv 2102.04393v1 · Section 5, Conclusion and Discussion, p. 35.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-620) · [All questions](../../../README.md)

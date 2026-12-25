# Can random-order continual linear classification, convex POCS, and smooth interpolating last-iterate SGD achieve a logarithm-free O(1/k) rate?

FRL-809 · Revision 1 · Open question · Adapted from the formulation of 18 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-809.html)

Optimization › Continual classification and interpolating SGD · Random-order convex POCS and smooth convex interpolating last-iterate SGD · Logarithm-free O(1/k) forgetting rate and sharp (2 − βη) exponent

For quadratic affine tasks (continual linear regression), random-order sequential projections and constant-stepsize last-iterate SGD now match the exact logarithm-free O(‖x_1 − x*‖^2 / k) lower bound. Whether non-quadratic closed convex sets—such as polyhedral cones in continual linear classification—and general β-smooth convex interpolating losses also avoid logarithmic penalties, and what exact exponent governs (2 − βη)^(−1), remain open.

## Formulation

Consider jointly realizable tasks z ~ Z with nonempty closed convex solution sets C_z ⊆ ℝ^d such that C* = ⋂_z C_z is nonempty and contains x*. In weakly-regularized continual linear classification on jointly separable binary tasks S_z, C_z = {w in ℝ^d : y_i w^T x_i ≥ 1 for all (x_i, y_i) in S_z} is a polyhedral cone, and sequential Euclidean projections x_{t+1} = Π_{C_{z_t}}(x_t) coincide with constant-stepsize (η = 1) SGD on the 1-smooth convex interpolating losses f(x; z) = (1/2) dist(x, C_z)^2. More generally, let f(·; z) be β-smooth and convex with zero gradient variance at x*, F(x) = E_z[f(x; z)], and x_{t+1} = x_t − η ∇f(x_t; z_t) for constant 0 strictly less than η strictly less than 2/β.

$$
\frac{\|x_1-x^*\|^2}{\eta T}\lesssim\sup_{f\in\mathcal{F}_{\beta,\mathrm{interp}}}\mathbb{E}[F(x_T)-F(x^*)]\lesssim\frac{\|x_1-x^*\|^2\log^3(eT)}{\eta(2-\beta\eta)^3 T},\quad \mathbb{E}[\mathrm{Forgetting}_k]\lesssim\frac{\|x_1-x^*\|^2\log^2(ek)}{k}.
$$

Does random-order continual linear classification (equivalently, random Projections Onto Convex Sets) and more generally constant-stepsize last-iterate SGD in the β-smooth convex interpolation regime satisfy an exact logarithm-free O(‖x_1 − x*‖^2 / k) universal forgetting and excess-risk rate, or are logarithmic factors Ω((log k)/k) unavoidable for non-quadratic convex solution sets with horizon-independent stepsizes? Additionally, what is the sharp exponent of (2 − βη)^(−1) as η approaches 2/β?

## What the evidence establishes

- **Evron et al. · 1 Jan 2026** · [Section 6.1–6.2, Theorems 14–15, pp. 10–11, p. 10](<https://arxiv.org/pdf/2504.04579v3#page=10>) — Establishes the first dimension- and complexity-independent universal rate O(‖w_0 − w*‖^2 / k^(1/4)) for random-order convex POCS and weakly-regularized continual linear classification via reduction to stepwise-optimal SGD.
- **Attia et al. · 28 Jul 2025** · [Table 1, p. 3, and Theorem 1, p. 6, p. 6](<https://arxiv.org/pdf/2507.11274v2#page=6>) — Improves constant-stepsize last-iterate smooth convex interpolating SGD at the greedy stepsize η = 1/β from O(T^(−1/4)) to O(T^(−1/2)), and Õ(T^(−(1 − βη/2))) for general η strictly below 2/β.
- **Levinstein et al. · 24 Oct 2025** · [Theorem 4.6, p. 7, p. 7](<https://arxiv.org/pdf/2506.06501v2#page=7>) — Achieves exact O(1/k) forgetting in random-order continual linear regression by introducing increasing regularization schedules rather than unregularized constant-stepsize projections.
- **Schliserman & Koren · 18 Oct 2026** · [Section 1.1, pp. 3–4, Theorem 1, p. 5, Theorem 2, p. 11, and Corollaries 1 and 3, pp. 18–20, p. 3](<https://arxiv.org/pdf/2610.25469v1#page=3>) — Uses multiscale virtual-iterate coupling to remove all logarithms in the quadratic affine case (exact 10‖x_1 − x*‖^2 / k) while reaching O(log^2(ek)/k) for general convex POCS and O(log^3(eT)/(η(2−βη)^3 T)) for smooth interpolating SGD, posing log-necessity and (2−βη) scaling as open.

Logarithm-free O(1/k) bounds for quadratic affine subspaces (continual linear regression / randomized Kaczmarz), rates using horizon-dependent or increasing regularization schedules, iterate-averaged SGD bounds, or logarithmic lower bounds built from non-smooth convex Lipschitz losses do not settle non-quadratic convex POCS or smooth interpolating last-iterate SGD.

## Source

Matan Schliserman, Tomer Koren · [Near-Optimal Last-Iterate Convergence of SGD in the Smooth Interpolation Regime](<https://arxiv.org/pdf/2610.25469v1#page=3>) · arXiv 2610.25469v1 · Section 1.1, Open problems, pp. 3–4, Theorem 1, p. 5, and Appendix A.1–A.2, pp. 18–20.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-809) · [All questions](../../../README.md)

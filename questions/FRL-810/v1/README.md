# How do deep network architectures determine the regularity moduli and non-exponential-in-depth convergence basins of continual learning in homogeneous DNNs?

FRL-810 · Revision 1 · Open question · Adapted from the formulation of 29 Jun 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-810.html)

Optimization › Deep continual learning basin geometry · Weakly-regularized continual learning in r-homogeneous deep neural networks · Architecture-dependent regularity moduli (ε, δ, κ) and depth scaling

Weakly-regularized continual learning in r-homogeneous deep networks Γ-converges to sequential projections onto nonconvex task margin sets, where global convergence fails even for four parameters while generic smoothness bounds yield local convergence radii and rates that decay exponentially with depth. Determining how concrete architectures govern these regularity moduli and prevent subspace trapping remains open.

## Formulation

Let f(·; Θ) : X → ℝ be an r-positively-homogeneous deep network (f(x; cΘ) = c^r f(x; Θ) for all c strictly positive) that is G-Lipschitz and β-smooth in Θ in ℝ^p. Given M jointly separable binary tasks {(X^(m), y^(m))}, define the nonconvex task margin sets C_m = {Θ̄ in ℝ^p : y_i^(m) f(x_i^(m); Θ̄) ≥ 1 for all i} with nonempty intersection C* = ⋂_m C_m. As weak regularization λ vanishes, continual iterates converge in direction to sequential nonconvex projections Θ̄_t in Π_{C_{τ(t)}}(Θ̄_{t−1}). Under (ε, δ)-prox-regularity of each C_m and κ-linear regularity of {C_m} on B_{δ/2}(Θ*), generic bounds give δ = εr/(β‖Θ*‖) and contraction exponent proportional to r^2/(G^2‖Θ*‖^2), both degrading exponentially in depth L.

$$
\mathbb{E}[\max_{m}F_m(\bar{\Theta}_k)]\le G\exp\!\Bigl(-\frac{k r^2}{4 M G^2\|\Theta^*\|^2}\Bigr)d(\bar{\Theta}_0,C^*),\qquad \delta=\frac{\varepsilon r}{\beta\|\Theta^*\|}.
$$

For concrete deep homogeneous architectures A (varying width, residual connections, normalization, and smooth versus non-smooth ReLU activations), what are the sharp prox-regularity and linear-regularity moduli (ε(A), δ(A), κ(A)) of the nonconvex task margin sets C_m(A)? Under what overparameterization or architectural conditions strictly beyond the lazy NTK linearization do sequential margin projections avoid trapped subspaces and achieve polynomial-in-depth contraction rates and non-vanishing basins of attraction?

## What the evidence establishes

- **Evron et al. · 6 Jun 2023** · [Theorems 3.1, 4.12 and 4.15, pp. 3–7, p. 7](<https://arxiv.org/pdf/2306.03534v1#page=7>) — Establishes the linear-model (r = 1) reduction of weakly-regularized continual classification to convex POCS with global linear and universal convergence rates under cyclic and random orderings.
- **Peng & Risteski · 27 Mar 2022** · [Theorem 2.12, p. 5, and Section 5, pp. 11–12, p. 5](<https://arxiv.org/pdf/2203.14383v1#page=5>) — Shows that even two-layer nonlinear convolutional representations exhibit fundamental proper continual-learning obstructions absent in linear feature extraction.
- **Schliserman et al. · 29 Jun 2026** · [Theorems 1, 5, 6 and 15, pp. 5–12, and Section 5, p. 12, p. 12](<https://arxiv.org/pdf/2606.30559v1#page=12>) — Proves Γ-convergence to nonconvex margin projections for arbitrary-depth homogeneous DNNs, constructs a 4-parameter global failure counterexample, and proves generic (G, β)-dependent local linear rates, explicitly leaving architecture-specific moduli and depth effects open.

Linear (r = 1) convex-POCS analyses, infinite-width lazy NTK linearizations, single-task stationary homogeneous max-margin theorems, or abstract (G, β) local convergence guarantees that degrade exponentially with depth L do not characterize architecture-dependent regularity moduli or non-smooth ReLU basins.

## Source

Matan Schliserman, Gon Buzaglo, Itay Evron, Daniel Soudry · [Convergence of Continual Learning in Homogeneous Deep Networks](<https://arxiv.org/pdf/2606.30559v1#page=12>) · COLT 2026 · arXiv 2606.30559v1 · Theorems 1, 5, 6 and 15, pp. 5–12, and Section 5, Discussion, p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-810) · [All questions](../../../README.md)

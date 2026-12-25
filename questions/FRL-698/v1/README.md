# Under what kernel and energy conditions do pure Wasserstein-2 MMD/KSD flows and low-temperature mean-field Langevin dynamics converge globally without uniform log-Sobolev inequalities?

FRL-698 · Revision 1 · Open question · Adapted from the formulation of 11 Jun 2019 · [FrontierRL](https://frontierrltheory.com/questions/frl-698.html)

Optimization › Wasserstein gradient flows · Interacting MMD/KSD and mean-field Langevin energies · Global non-asymptotic convergence rate

Pure Wasserstein-2 gradient flows for MMD and KSD lack displacement convexity and can stall at spurious particle configurations, while quantitative mean-field Langevin rates rely on uniform-in-time log-Sobolev constants that degenerate exponentially in 1/τ. Explicit global convergence criteria and polynomial-time rates without uniform LSI remain open.

## Formulation

Let P_2(ℝ^d) be the space of Borel probability measures with finite second moment under the quadratic Wasserstein metric W_2. Consider (i) the pure MMD Wasserstein-2 gradient flow ∂_t μ_t = ∇ · (μ_t ∇((μ_t − π) * k)) of F_MMD(μ) = (1/2) MMD_k^2(μ, π) for a characteristic kernel k and target π in P_2(ℝ^d) (and its KSD analogue), and (ii) mean-field Langevin dynamics ∂_t μ_t = ∇ · (μ_t ∇(δF/δμ)(μ_t)) + τ Δμ_t minimizing F_τ(μ) = F(μ) + τ Ent(μ) for a linearly convex smooth functional F with non-convex first variation δF/δμ and positive temperature τ.

$$
\partial_t \mu_t=\nabla\!\cdot\!\left(\mu_t\nabla\frac{\delta F}{\delta \mu}(\mu_t)\right)+\tau\Delta\mu_t,\qquad F_{\mathrm{MMD}}(\mu)=\frac{1}{2}\mathrm{MMD}_k^2(\mu,\pi).
$$

For which explicit kernels k and full-support initializations μ_0 does the pure W_2 gradient flow of F_MMD (or KSD) converge globally to π at an explicit non-asymptotic rate without assuming an a priori trajectory Łojasiewicz inequality? Furthermore, for linearly convex smooth energies F with non-convex first variation, can mean-field Langevin dynamics (or annealed schedules τ_t → 0) converge in poly(1/ε, 1/τ) time without uniform LSI, or is exp(Ω(1/τ)) metastability unavoidable?

## What the evidence establishes

- **Arbel et al. · 11 Jun 2019** · [Section 3, Propositions 1–4, pp. 3–4, Conjecture, p. 6, and p. 8, p. 6](<https://arxiv.org/pdf/1906.04370v1#page=6>) — Constructs the Wasserstein-2 gradient flow of squared MMD, proves energy dissipation, and establishes global convergence only under a trajectory-dependent Łojasiewicz condition or noise injection.
- **Korba et al. · 20 May 2021** · [Section 1, p. 2, Proposition 2, p. 4, Theorem 7, p. 6, and p. 9, p. 6](<https://arxiv.org/pdf/2105.09994v1#page=6>) — Analyzes the Wasserstein-2 gradient flow of Kernel Stein Discrepancy, proving local exponential decay near equilibrium while exhibiting spurious stationary traps for finite particle systems.
- **Nitanda et al. · 25 Jan 2022** · [Section 3, Theorems 1–2, p. 6, and Future work, p. 7, p. 7](<https://arxiv.org/pdf/2201.10469v1#page=7>) — Proves global exponential convergence of continuous and discrete mean-field Langevin dynamics under a uniform proximal-Gibbs LSI constant, leaving avoidance of exponential-in-1/τ Holley–Stroock dependence open.
- **Chizat · 2 Feb 2022** · [Section 3, Theorem 3.2, p. 6, and Section 4, Theorem 4.1, p. 2, p. 6](<https://arxiv.org/pdf/2202.01009v1#page=6>) — Establishes exponential convergence and annealing guarantees for mean-field Langevin dynamics under a uniform family of log-Sobolev inequalities whose constant still degrades exponentially at low temperature.

Convergence proofs that modify the transport geometry (adding Fisher–Rao birth–death terms), assume a uniform-in-time Holley–Stroock LSI constant, or hold only locally in a χ^2 neighborhood of π do not answer pure W_2 and low-temperature mean-field Langevin dynamics.

## Source

Michael Arbel, Anna Korba, Adil Salim, Arthur Gretton · [Maximum Mean Discrepancy Gradient Flow](<https://arxiv.org/pdf/1906.04370v1#page=6>) · arXiv 1906.04370v1 · Section 3, p. 6, and Section 5, Future work, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-698) · [All questions](../../../README.md)

# What is the minimax L2 estimation rate for discontinuous Brenier optimal transport maps, and is continuous Sinkhorn contraction 1 − Θ(λ/c_∞) or 1 − Θ(λ^2/c_∞^2) for general bounded log-densities?

FRL-702 · Revision 1 · Open question · Adapted from the formulation of 1 Jul 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-702.html)

Optimization › Optimal transport and Sinkhorn · Discontinuous Brenier maps and non-log-concave continuous EOT · Minimax L2 map risk and Sinkhorn contraction exponent

Joint minimax rates for entropic OT cost and coupling density on [0, 1]^d were recently settled, and continuous Sinkhorn reached 1 − Θ(λ^2/c_∞^2) contraction for bounded log-densities versus 1 − Θ(λ/c_∞) for log-concave marginals. Both the sharp minimax L2 rate for discontinuous Brenier maps on non-convex supports and the λ vs. λ^2 Sinkhorn exponent remain open.

## Formulation

Let μ, ν in P_2(ℝ^d) be compactly supported probability measures with μ absolutely continuous, quadratic cost c(x, y) = (1/2)‖x − y‖_2^2, and unique Brenier optimal transport map T_0 = ∇φ_0 pushing μ to ν. For positive regularization λ, consider the entropic OT problem min_{π in Π(μ, ν)} ∫ c dπ + λ KL(π ‖ μ ⊗ ν) solved by Sinkhorn iterates (f_k, g_k) with dual sub-optimality gap Δ_k, and empirical estimators T̂ built from n i.i.d. samples from μ and ν.

$$
\inf_{\hat{T}}\sup_{(\mu,\nu)}\mathbb{E}\|\hat{T}-T_0\|_{L^2(\mu)}^2,\qquad \Delta_{k+1}\le \bigl(1-\Theta(\lambda^{\gamma}/c_\infty^{\gamma})\bigr)\Delta_k\quad (\gamma\in\{1,2\}).
$$

First, when μ and ν have smooth bounded densities on possibly non-convex or disconnected compact supports so that T_0 = ∇φ_0 has a codimension-one jump set (violating Caffarelli smoothness), what is the exact minimax L2(μ) estimation risk for T_0 and can an entropic barycentric estimator attain it? Second, for general non-log-concave continuous marginals with bounded log-density oscillation and cost bound c_∞, is worst-case Sinkhorn dual contraction 1 − Θ(λ/c_∞) or is Ω(c_∞^2/λ^2) iterations unavoidable?

## What the evidence establishes

- **Hütter & Rigollet · 14 May 2019** · [Section 1, Theorem 4, p. 2, and Section 3, Theorem 2, p. 6, p. 6](<https://arxiv.org/pdf/1905.05828v1#page=6>) — Establishes the minimax rate n^{−2α/(2α − 2 + d)} for smooth C^α strongly convex Brenier potentials while showing no uniform rate exists without regularity assumptions.
- **Manole et al. · 26 Jul 2021** · [Section 1, p. 3, and Section 2, Theorem 3, p. 8, p. 8](<https://arxiv.org/pdf/2107.12364v1#page=8>) — Proves plug-in optimal transport estimators match minimax rates under Lipschitz and Caffarelli convex-support regularity, leaving discontinuous Brenier maps open.
- **Pooladian & Niles-Weed · 24 Sept 2021** · [Section 1, Conjecture, p. 2, and Section 3, Theorems 3–5, pp. 7–8, p. 7](<https://arxiv.org/pdf/2109.12004v1#page=7>) — Analyzes the Sinkhorn barycentric entropic map estimator under smoothness and strong-convexity assumptions, conjecturing sharper convergence rates.
- **Chizat et al. · 1 Jul 2024** · [Section 1, Theorems 1.1–1.3, pp. 2–3, p. 2](<https://arxiv.org/pdf/2407.01202v1#page=2>) — Proves polynomial-in-λ continuous Sinkhorn contraction of 1 − Θ(λ/c_∞) for log-concave marginals and 1 − Θ(λ^2/c_∞^2) for bounded log-densities, leaving the sharp non-log-concave exponent open.
- **Leung et al. · 22 Dec 2026** · [Section 1, Theorem 1.1, p. 2, and Section 4, p. 17, p. 2](<https://arxiv.org/pdf/2612.36049v1#page=2>) — Resolves joint (n, ε) minimax estimation rates for entropic OT cost and coupling density on [0, 1]^d while leaving unregularized discontinuous Brenier map rates open.

Minimax map rates assuming convex supports and C^{s+1} strongly convex Brenier potentials, entropic cost or coupling-density rates, and Sinkhorn contraction bounds restricted to log-concave marginals do not resolve discontinuous maps or non-log-concave Sinkhorn scaling.

## Source

Lénaïc Chizat, Alex Delalande, Tomas Vaškevičius · [Sharper Exponential Convergence Rates for Sinkhorn's Algorithm in Continuous Settings](<https://arxiv.org/pdf/2407.01202v1#page=2>) · arXiv 2407.01202v1 · Section 1, Theorems 1.1–1.2 and Open Questions, pp. 2–3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-702) · [All questions](../../../README.md)

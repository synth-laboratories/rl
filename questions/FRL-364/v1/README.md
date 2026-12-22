# Can adaptive sampling inflate Matérn confidence intervals at a fixed point?

FRL-364 · Revision 1 · Open question · Posed 15 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-364.html)

Learning theory › Online kernel regression · Matérn covariance · Pointwise confidence width

Adaptive sampling can require much wider kernel regression confidence intervals than an independent design. A sharp lower bound is known for a specially constructed additive kernel, and the question is whether an ordinary Matérn kernel has the same inflation.

## Formulation

Fix integer d≥1 and positive ν. Use the usual isotropic Matérn-ν kernel k on [0,1]^d with unit variance and length scale. The unknown f has RKHS norm at most one. At round j choose xⱼ using preceding locations and observations and independent randomization, then observe yⱼ=f(xⱼ)+εⱼ with independent standard Gaussian noises εⱼ. Define the zero-mean surrogate GP with unit regularization by μₙ(x)=kₙ(x)ᵀ(Kₙ+I)⁻¹y and σₙ²(x)=k(x,x)−kₙ(x)ᵀ(Kₙ+I)⁻¹kₙ(x), where Kₙ is the Gram matrix, y=(y₁,…,yₙ) and kₙ(x) contains the kernel evaluations. Let γₙ=sup_{x₁,…,xₙ} log det(I+Kₙ). Define ρₙ^{pt}(x,δ) as the infimum of deterministic r≥0 for which |f(x)−μₙ(x)|≤rσₙ(x) has probability at least 1−δ for every f and online design. A design may depend on n.

$$
\rho_n^{\mathrm{pt}}(x_0,1/4)=\Omega(\sqrt{\gamma_n})
$$

For which fixed d and ν does there exist a point x₀ in the cube, independent of n and the data, where the displayed lower bound holds for every sufficiently large n? A matching upper bound in n is known, and γₙ grows as n^{d/(2ν+d)}. The unit cube, kernel and noise scales, confidence level and fixed-point quantifiers make the authors’ Matérn direction precise as an editorial benchmark.

## What the evidence establishes

- **Vakili et al. · Aug 2021** · [Open Problem and Section 4, p. 4](<https://proceedings.mlr.press/v134/vakili21a/vakili21a.pdf#page=4>) — Vakili and coauthors posed the broader problem of reducing general online confidence widths from the square-root information-gain scale toward logarithmic growth. Their discussion highlights Matérn and squared exponential kernels.
- **Hu & Simchi-Levi · 15 Nov 2026** · [Theorem 3.3, equation (3.5), p. 7](<https://arxiv.org/pdf/2611.19772v1#page=7>) — For arbitrary online designs and sub-Gaussian noise, the standard surrogate GP interval has multiplier 1+√γₙ up to constants at fixed confidence, with simultaneous coverage over all sample sizes and points.
- **Hu & Simchi-Levi · 15 Nov 2026** · [Theorem 4.2 and Corollary 4.3, p. 9](<https://arxiv.org/pdf/2611.19772v1#page=9>) — A fixed two-dimensional additive kernel with linear and periodic Sobolev components exhibits the same square-root information-gain inflation at a prescribed point under an adaptive design with Gaussian noise.
- **Janz et al. · 25 Aug 2026** · [Table 2 and surrounding discussion, p. 18](<https://arxiv.org/pdf/2608.24450v1#page=18>) — The Matérn maximum information gain on the unit cube is of order n^{d/(2ν+d)}, establishing the polynomial size of the target if the confidence-width lower bound transfers.

The question fixes the surrogate Gaussian-process mean and variance and permits arbitrary online designs. A guarantee for another estimator or only for one specific bandit policy has different scope.

## Source

Haichen Hu, David Simchi-Levi · [Tight Sequential Confidence Intervals for Online Kernel Regression](<https://arxiv.org/pdf/2611.19772v1#page=10>) · arXiv 2611.19772v1 · Section 5, first direction in Discussion, p. 10.

[Broader original question · COLT 2021, p. 4](<https://proceedings.mlr.press/v134/vakili21a/vakili21a.pdf#page=4>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-364) · [All questions](../../../README.md)

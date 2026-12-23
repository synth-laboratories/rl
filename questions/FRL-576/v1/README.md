# How do missing features and the number of available actions affect regret?

FRL-576 · Revision 1 · Open question · Adapted from the formulation of 9 Jul 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-576.html)

Partial observability › Linear bandits · Random masks on low-rank actions · Expected regret

A learner sees only a random share of the features of every offered action before choosing one. How do the fraction of visible coordinates and the number of offered actions jointly affect the best achievable regret?

## Formulation

In each of T≥2 rounds, K≥4 action vectors Xₜ,ᵢ are sampled independently from a fixed law supported on an unknown m-dimensional linear subspace of Rᵈ with 1≤m≤d. The norm is at most Bₓ. The second-moment matrix has rank m and its nonzero eigenvalues lie in [λ₋,λ̄], where λ̄≥λ₋ and λ₋ is positive, with mλ₋≤Bₓ². For an orthonormal basis U of the subspace assume maxⱼ||Uⱼ,·||₂≤μ√(m/d) with μ≥1. Each coordinate of every vector is revealed independently with known probability p, independently of the vectors. The learner sees the masks and revealed entries of the whole slate, then selects an index Iₜ and observes Xₜ,ᵢᵀθ+ηₜ with i=Iₜ. The unknown θ belongs to the same subspace and has norm at most S. The noise is centered and R-sub-Gaussian conditional on the past, the current slate and masks, and the choice. The oracle sees the entire unmasked slate and knows θ. Write ℐ for the class of laws and parameters satisfying these conditions.

$$
\inf_{\pi}\sup_{P\in\mathcal I}\mathbb E_P^\pi\!\left[\sum_{t=1}^{T}\left(\max_{i\in[K]}X_{t,i}^{\mathsf T}\theta-X_{t,I_t}^{\mathsf T}\theta\right)\right].
$$

Find matching bounds up to logarithms for the joint dependence on p, K and T. Allow d to grow, with p in (0,1] and pd≥C₀μ²m log(8mKT³) for sufficiently large universal C₀ and any nonempty model class. Keep m and the positive scalar bounds fixed and state their effect. The learner may know the bounds, d, m, K, T and p, with no extra training data. Is the p-dependent cost multiplying √T necessary, or can masking be charged as an additive learning cost?

## What the evidence establishes

- **Dasarathy et al. · 9 Jul 2026** · [Theorem 2, Equation (7), and Appendix F, p. 11](<https://arxiv.org/pdf/2607.08971v1#page=11>) — Beyond an ordinary square-root term the analysis pays a startup cost proportional to 1/(p⁴K) and a term proportional to √T/(p²√K), suppressing fixed factors and logarithms. The lower spectral bound controls the condition parameter uniformly.
- **Dasarathy et al. · 9 Jul 2026** · [Theorem 4, pp. 12–13, and Appendix H, p. 13](<https://arxiv.org/pdf/2607.08971v1#page=13>) — A separate penalty for missingness follows from a rank-three construction in dimension four. Its fixed dimension cannot meet the mask threshold here as T grows.
- **Kim et al. · Apr 2023** · [Section 4, pp. 5–6, p. 5](<https://proceedings.mlr.press/v206/kim23b/kim23b.pdf#page=5>) — With Bernoulli masks, the Bayesian oracle conditions its choices on masked features. The full-information oracle in this question sees the actual hidden entries.

The comparison gives the oracle all features of the current slate. The learner sees the indexed masks and revealed entries, then receives one scalar reward. The authors ask for sharp dependence on p and K. This formulation uses the sufficient mask condition from Equation (7) with polynomially small failure probability.

## Source

Gautam Dasarathy, Vineet Gattani, Lalit Jain · [Stochastic Linear Bandits with Partially Observed Actions](<https://arxiv.org/pdf/2607.08971v1#page=13>) · arXiv 2607.08971v1 · Section 7 after Theorem 4, p. 13, and Section 9, p. 15, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-576) · [All questions](../../../README.md)

# Can local visitation imbalances control low-rank successor-measure error?

FRL-276 · Revision 1 · Open question · Posed 5 Sept 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-276.html)

Successor representations › Discounted future occupancy · Finite Markov chains · Row-sensitive matrix error

A learner may visit neighboring states at similar frequencies even if the rarest and most frequently visited states are far apart. Can a bound on its estimated low-rank future-occupancy representation use just those local visitation ratios?

## Formulation

Let P be an unknown n-state row-stochastic matrix with supplied strictly positive invariant probability ν. Fix γ in (0,1), integer k≥0 and integer rank r from 1 through n−1. Draw Zₓ≥1 independent next states from each row x, independently across rows, keeping Zₓ fixed. Let P̂ be the matrix of empirical row frequencies. Define M=P^k(I−γP)⁻¹ and M̂=P̂^k(I−γP̂)⁻¹. Use L²(ν) singular values and rank-r singular value decomposition truncations [·]ᵣ, with a fixed rule for ties in the empirical truncation. The weighted adjoint is A†=D⁻¹AᵀD for D=diag(ν). Let σᵢ be the singular values of M in decreasing order. Assume a positive gap Δᵣ=σᵣ−σᵣ₊₁ and define Cᵣ=σ₁ max(‖M‖₂,∞,‖M†‖₂,∞)/(σᵣΔᵣ), where ‖A‖₂,∞ is the operator norm from L²(ν) to the maximum norm. Let L_edge be the maximum over pairs (x,y) with P(x,y) positive of (ν(x)+ν(y))/(Zₓν(y)).

$$
\|[\widehat M]_r-[M]_r\|_{2,\infty}\le CC_r\Gamma_\delta,\quad\Gamma_\delta=\max\{k,(1-\gamma)^{-1}\}^2\sqrt{L_{\rm edge}\log((k+2)rn/\delta)}
$$

Do positive universal constants C and c exist such that for every such chain, counts and δ in (0,1), this bound holds with probability at least 1−δ whenever Γδ≤c min(1,Δᵣ)? This tests the authors’ local-ratio suggestion in the single-action setting with supplied invariant weights. The population gap follows the proof in Appendix C. The small-perturbation regime, tie rule and logarithm involving k are explicit editorial choices.

## What the evidence establishes

- **Dubail et al. · 28 Aug 2026** · [Theorem 1, Eq. (2), and Appendix C.3, PDF pp.27–29, p. 5](<https://arxiv.org/pdf/2509.05193v3#page=5>) — The paper reports a rank-truncated error bound whose sampling factor uses all pairs of states. The derivation separates estimation and approximation errors and uses the population singular gap. The introductory sentence on p.5 describes the singular values as empirical.
- **Dubail et al. · 28 Aug 2026** · [Theorem 7, p. 26](<https://arxiv.org/pdf/2509.05193v3#page=26>) — The paper reports that the untruncated successor estimate concentrates in weighted spectral norm using just the sampling and visitation ratios between neighboring states.
- **Stojanovic et al. · Dec 2023** · [Theorem 3, Model II(a) in PDF p.3, p. 4](<https://proceedings.neurips.cc/paper_files/paper/2023/file/f334c3375bd3744e98a0ca8eaa2403b0-Paper-Conference.pdf#page=4>) — For a low-rank transition matrix, a spectral estimator of a directly observed transition-frequency matrix has rowwise error guarantees. Its transition error estimate contains an inverse minimum sampling probability.

The weighted spectral norm alone, unknown SVD weights, and direct noisy samples of the successor matrix are different settings.

## Source

Bastien Dubail, Stefan Stojanovic, Alexandre Proutière · [Shift Before You Learn: Enabling Low-Rank Representations in Reinforcement Learning](<https://arxiv.org/pdf/2509.05193v3#page=25>) · arXiv 2509.05193v3 · Appendix C.1, Dependence on the uniformity of the measure, p. 25.

[Original formulation · September 2025 preprint, p. 31](<https://arxiv.org/pdf/2509.05193v1#page=31>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-276) · [All questions](../../../README.md)

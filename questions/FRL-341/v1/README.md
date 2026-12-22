# What is the leading coverage error of symmetric inference after UCB?

FRL-341 · Revision 1 · Open question · Posed 22 Sept 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-341.html)

Learning theory › Post-bandit inference · Gaussian UCB · Symmetric Type-I error

Upper-confidence-bound exploration distorts the usual Gaussian test on a tied-optimal arm. Its first-order errors in the two tails have opposite signs, leaving the precision of ordinary symmetric confidence intervals unresolved.

## Formulation

Take K≥2 fixed stochastic bandit arms, each with an independent, identically distributed Gaussian reward stream of mean μₐ and variance σₐ² strictly positive, with independence across arms. Initialize every arm once. At each later round t, UCB-f maximizes the sample mean plus fₜ/√Nₐ(t−1), where Nₐ counts past pulls. The positive exploration function f is fixed in advance, eventually continuously differentiable and nondecreasing, with limsup t f′ₜ/fₜ strictly below 1/2 and liminf fₜ²/(2ν² log t) strictly above 1 for ν=maxₐ σₐ. Assume the best-arm set O has at least two members. Fix i∈O and α∈(0,1). Write Z_{i,T}=√Nᵢ(T)(μ̂ᵢ(T)−μᵢ)/σᵢ and z_{α/2}=Φ⁻¹(1−α/2), with Φ the standard normal CDF, known variance and deterministic horizon T.

$$
\Pr\{|Z_{i,T}|>z_{\alpha/2}\}-\alpha
$$

For each fixed instance, significance level and admissible bonus schedule, characterize the signed rejection error beyond its first-order cancellation, including the leading nonzero asymptotic term when it exists. The current first-order expansion gives error o(1/f_T), and the remaining rate may depend on the bonus schedule. A fixed tie order is an editorial convention.

## What the evidence establishes

- **Han et al. · 9 Dec 2024** · [Theorem 4.2 and Corollary 4.3, p. 13](<https://arxiv.org/pdf/2412.06126v1#page=13>) — For a horizon-tuned UCB family with common Gaussian variance, the authors provide quantitative bounds on normal approximation error and coverage error.
- **Chen & Lu · 6 Mar 2025** · [Theorem 3.1, p. 10](<https://arxiv.org/pdf/2503.04855v1#page=10>) — For generalized UCB with two arms, a joint central limit theorem describes the dependence between pull counts and sample-mean fluctuations, including the small-gap regime. It gives an asymptotic distribution at the leading scale.
- **Wang et al. · 22 Sept 2026** · [Theorem 2, p. 12](<https://arxiv.org/pdf/2608.01069v2#page=12>) — For a tied-optimal arm under UCB-f, the September revision gives expected z-statistic bias −σ_i(1−1/|O|)/f_T to leading order.
- **Wang et al. · 22 Sept 2026** · [Theorem 3 and Corollaries 2–3 (discussion continues on p. 18), p. 17](<https://arxiv.org/pdf/2608.01069v2#page=17>) — The first-order distributional expansion for Gaussian UCB-f identifies opposite signed changes in the one-sided rejection probabilities. The symmetric test has error o(1/f_T).

An estimated reward variance, non-Gaussian reward distribution or data-dependent stopping time changes the inferential model.

## Source

Lisu Wang, Yilun Chen, Jiaqi Lu · [Sharp Characterization of Bias in Post-Bandit Inference](<https://arxiv.org/pdf/2608.01069v2#page=18>) · arXiv 2608.01069v2 · Section 5.2, paragraph following Corollary 3, p. 18.

[Original formulation · September 2026 preprint, p. 18](<https://arxiv.org/pdf/2608.01069v2#page=18>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-341) · [All questions](../../../README.md)

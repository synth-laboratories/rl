# What are the remaining critical Wald limits under variance-aware UCB?

FRL-469 · Revision 1 · Open question · Posed 6 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-469.html)

Learning theory › Adaptive bandit inference · Two bounded arms · Weak convergence

When estimated reward variances control exploration, an optimal arm can receive an unstable number of observations. The studentized errors of the individual arm means have Gaussian limits under suitable conditions, while certain horizon-dependent linear combinations can have non-Gaussian limits.

## Formulation

Fix ρ strictly above one. For each known integer horizon T≥3, let two independent IID reward streams on [0,1] have means μ₁ and μ₂, with arm 1 strictly better than arm 2, and positive standard deviations σ₁ and σ₂. Their laws may vary with T. Pull each arm once in fixed order, then maximize its sample mean plus max(σ̂ₐ√(c/n), c/n), where σ̂ₐ is the empirical standard deviation computed with variance divisor n, c=ρ log T and n is its completed pull count. Resolve ties by a fixed rule. Write Nₐ for the terminal counts and assume Nₐσₐ²→∞ in probability for both arms. Along a subsequence T→∞ require √c(1−(μ₁−μ₂)/(σ₂√(c/T)))→ξ∈ℝ, c^(3/4)σ₁/σ₂→0 and c^(3/2)/(σ₂√T)→0. For deterministic u_T≥0 with u_T/[(σ₁/σ₂)c^(1/4)]→∞, use the terminal empirical means X̄ₐ and empirical standard deviations σ̂ₐ in the statistic.

$$
W_T=\frac{(\bar X_1-\mu_1)+u_T(\bar X_2-\mu_2)}{\sqrt{\hat\sigma_1^2/N_1+u_T^2\hat\sigma_2^2/N_2}}
$$

Identify all possible subsequential weak limits and the relative scaling conditions that select them. All asymptotic assertions concern the chosen subsequence of horizons and the probability law induced by the policy. Set the statistic to zero when its denominator vanishes. This is the case left open in Corollary 3.5, with both limiting critical scale parameters zero and a diverging coefficient ratio. The leading count limit has an atom at zero, leaving the relative contributions of the two sample means undetermined there.

## What the evidence establishes

- **Fan et al. · 6 Oct 2026** · [Proposition 2.6, p. 8](<https://arxiv.org/pdf/2412.08843v3#page=8>) — The rescaled optimal-arm count N₁√c/T tends in distribution to 2(−ξ−G₂)₊, with G₂ standard normal. Its mass at zero is Φ(ξ), strictly between zero and one.
- **Fan et al. · 6 Oct 2026** · [Theorem 3.1, p. 10](<https://arxiv.org/pdf/2412.08843v3#page=10>) — Under the diverging effective sample sizes in the setup, the ordinary Wald statistic has a standard normal limit for each fixed nonzero coefficient vector, even when the final allocation is unstable.
- **Fan et al. · 6 Oct 2026** · [Corollary 3.5, p. 12](<https://arxiv.org/pdf/2412.08843v3#page=12>) — Finite limiting coefficient ratios have explicit Wald limits. Diverging ratios give standard normal limits when at least one of the limiting critical scale parameters b and g is positive.
- **Fan et al. · 6 Oct 2026** · [Lemma B.2, p. 34](<https://arxiv.org/pdf/2412.08843v3#page=34>) — The two studentized arm-mean errors converge jointly with the principal rescaled count to independent standard normals G₁,G₂ and the count function 2(−ξ−G₂)₊ in the case of zero critical coordinates.

An anytime exploration bonus, three or more arms, or inference under a fixed coefficient vector would be a different problem.

## Source

Yingying Fan, Yuxuan Han, Jinchi Lv, Xiaocong Xu, Zhengyuan Zhou · [Allocation Stability and Wald Inference under Variance-Aware UCB](<https://arxiv.org/pdf/2412.08843v3#page=17>) · arXiv 2412.08843v3 · Section 6 (Discussion), the case b=g=0 and τ_T→∞, and Remark 3.7 on p. 13, p. 17.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-469) · [All questions](../../../README.md)

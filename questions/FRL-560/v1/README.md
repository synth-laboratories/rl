# What is the sharp confidence cost of estimating scores with several noisy judges?

FRL-560 · Revision 1 · Open question · Adapted from the formulation of 6 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-560.html)

Learning theory › Fixed-budget estimation · Multiple judges with heterogeneous variances · Minimax quantile of score-vector error

Judges can have different prices and different precision on each response. When evaluations share a fixed budget, how does high confidence change the best attainable estimate of the full score vector?

## Formulation

There are K queries and J judges. Each judge j costs a known cⱼ strictly above zero per evaluation. Asking judge j to score query k gives a conditionally fresh draw from a fixed law Pₖⱼ on [0,R] with mean sₖ, the same for all judges on that query, and variance σ²ₖⱼ. An algorithm receives K, J, R, the costs, the variance array σ², a budget B, a norm parameter p ∈ [1,∞], and confidence parameter δ ∈ (0,1/4]. It adaptively chooses query–judge pairs, stays within B on every sample path, and returns an estimate of the unknown vector s(P). For a fixed variance array with each σ²ₖⱼ positive and at most R²/8, let the model class consist of all such collections of bounded laws with those variances and common query means.

$$
Q_{p,\delta}(B,\sigma,c,R)=\inf_{\mathcal A:\,\mathrm{cost}\le B}\;\inf\!\left\{r\ge 0:\sup_{P\in\mathcal P(\sigma,R)}\Pr_{P,\mathcal A}\!\left(\|\widehat s-s(P)\|_p>r\right)\le\delta\right\}
$$

Give matching upper and lower bounds with constants uniform in K, J, p, δ, R, costs and variances. Specify an explicit nonempty large-budget range, including any restrictions on confidence and integer sample counts. Allow the dimension, p and log(1/δ) to vary with B. What dependence on the price and variance of each judge is necessary throughout that range?

## What the evidence establishes

- **Lee et al. · 6 Nov 2026** · [Proposition 3.1 and Theorem 3.2, with Proposition A.1 on p. 19, p. 4](<https://arxiv.org/pdf/2605.23362v2#page=4>) — For inverse-variance weighting, the leading upper bound uses the smallest cost–variance product for each query and a factor √log(2K/δ). The optimization allows fractional allocations. The bound for realized sample counts includes an allocation-dependent remainder from the bounded range.
- **Lee et al. · 6 Nov 2026** · [Theorems 5.1–5.2 and §5.2, equation (12) on p. 8, p. 7](<https://arxiv.org/pdf/2605.23362v2#page=7>) — For δ≤1/16 a local bound has a confidence logarithm with a different allocation functional for finite p. A second local bound recovers the leading variance dependence in expectation. Equation (12) and the following maximum-error case give constant-probability bounds under the local and budget conditions.
- **Lee et al. · 6 Nov 2026** · [Section 5.3, Gaussian example, p. 9](<https://arxiv.org/pdf/2605.23362v2#page=9>) — For p=2 and one equal-variance Gaussian judge, the confidence cost enters additively in squared error. Multiplying the full leading term by log(1/δ) can overstate that cost.

This is a global minimax version of the joint confidence question in the November revision. It fixes the variance array and compares all bounded laws having those variances and common query means. The May preprint already asked for a matching high-probability lower bound. A fixed allocation for vector observations changes the sampling problem.

## Source

Junghyun Lee, Sanghwa Kim, Yassir Jedra, Alexandre Proutière, Se-Young Yun · [Instance-Optimal Estimation with Multiple LLM Judges on a Budget](<https://arxiv.org/pdf/2605.23362v2#page=9>) · arXiv 2605.23362v2 · Section 5.3, final paragraph, and Section 8 on p. 10, p. 9.

[Earlier high-probability question · May 2026 preprint, p. 10](<https://arxiv.org/pdf/2605.23362v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-560) · [All questions](../../../README.md)

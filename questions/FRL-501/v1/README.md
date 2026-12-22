# Can repeated task cycles achieve the optimal forgetting rate?

FRL-501 · Revision 1 · Open question · Posed Dec 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-501.html)

Learning theory › Continual learning · Cyclic exact linear task fitting · Worst-case final forgetting

A continual learner can revisit every task in a fixed cycle. Even when all tasks admit a shared linear predictor, each new fit can partially erase earlier fits. How much forgetting can remain after many complete cycles?

## Formulation

Let T≥2, m≥1 and d≥1 be integers. Take T real matrices X_i with d columns, arbitrary positive row counts and Euclidean operator norm at most one. Use zero target labels for every task and a unit initial parameter w₀ in ℝᵈ. This is the normalized linear setting in which the shared solution has been translated to the origin. Fitting task i to convergence from parameter w replaces w by its orthogonal projection P_i w onto the kernel of X_i. Train in the fixed order 1,2,…,T for m complete cycles. Put w_{mT}=(P_T⋯P₁)^m w₀. Forgetting is the mean of the squared training residuals of this final parameter over the T tasks.

$$
\exists C>0\quad \forall T,m,d, X_1,\ldots,X_T,w_0,\qquad \frac{1}{T}\sum_{i=1}^{T}\|X_i w_{mT}\|_2^2\le C\,\frac{T}{m}.
$$

Does one universal constant C work for every admissible task sequence, dimension, starting parameter and cycle count? The rate would improve the dimension-independent upper bound from quadratic to linear dependence on the number of tasks at a fixed number of cycles. Here m counts full cycles, so k=mT counts individual fits. The 2022 worst-case lower bound has order T/m for m≥T≥3.

## What the evidence establishes

- **Evron et al. · Jul 2022** · [Theorem 11 (and Theorem 10 on p. 9), p. 10](<https://proceedings.mlr.press/v178/evron22a/evron22a.pdf#page=10>) — With k=mT individual fits and m≥T≥3, the worst-case forgetting is at least T²/(24ek). Upper bounds depend on dimension or the square root of the cycle count. For symmetric cycle products the worst-case rate is already of order T/m.
- **Reich & Zalas · 17 Apr 2023** · [Theorem 4.3, (4.29), and Remark 4.8 (p. 20), p. 15](<https://arxiv.org/pdf/2205.13843v2#page=15>) — For each fixed collection of subspaces and initialization, the root mean squared distance to individual subspaces is o(1/√m) after m cycles. The asymptotic result does not quantify the uniform dependence on the number of tasks.
- **Jeong et al. · Dec 2023** · [Theorem 1 and Lemma 2 (p. 5), p. 4](<https://proceedings.neurips.cc/paper_files/paper/2023/file/d72ae75abaa70a3b19c5d4f436c680d1-Paper-Conference.pdf#page=4>) — The authors prove a dimension-independent O(T²/m) bound for forgetting. Their separate O(T/m) estimate controls the difference between successive powers of the cycle product. They ask whether the latter rate also holds for forgetting.
- **Evron et al. · 1 Jan 2026** · [Table 1 and Theorems 7–10 (pp. 7–8), p. 6](<https://arxiv.org/pdf/2504.04579v3#page=6>) — The paper establishes dimension-independent expected forgetting rates for random orderings, including sampling without replacement. Its comparison table records the existing deterministic cyclic upper bound T³/k and lower bound T²/k, with k the number of individual fits.
- **Dereziński & Dong · 28 Jun 2026** · [Theorem 3.1 and Corollaries 3.2–3.3 (pp. 8–9), p. 8](<https://arxiv.org/pdf/2606.29593v1#page=8>) — An AI-assisted positive-contraction theorem gives the optimal inverse-iteration expected residual rate for randomized Kaczmarz and independent quadratic interpolation SGD.
- **Yu & Diakonikolas · 25 Sept 2026** · [Theorem 1 and Section 1.2, p. 3](<https://arxiv.org/pdf/2609.32034v1#page=3>) — Geometry-dependent last-iterate residual bounds for classical cyclic single-row projections use matrix rank and normalized row correlations. General block projections and a uniform linear dependence on the number of tasks remain separate issues.
- **Schliserman & Koren · 18 Oct 2026** · [Appendix A.2, Corollary 3 (pp. 19–20), p. 19](<https://arxiv.org/pdf/2610.25469v1#page=19>) — For independent random task draws the expected final forgetting in unregularized linear regression is O(1/k) after k individual fits, including loss on the actual observed tasks.

For each fixed finite family of subspaces, cyclic projections already have geometric or finite convergence, with rates that can depend on the geometry. The question concerns one uniform worst-case bound over all such families for the final exact-fit iterate in the prescribed order.

## Source

Halyun Jeong, Mark Kong, Deanna Needell, William Swartworth, Rachel Ward · [Nearly Optimal Bounds for Cyclic Forgetting](<https://proceedings.neurips.cc/paper_files/paper/2023/file/d72ae75abaa70a3b19c5d4f436c680d1-Paper-Conference.pdf#page=9>) · NeurIPS 2023 · Section 5, first question in Future Work, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-501) · [All questions](../../../README.md)

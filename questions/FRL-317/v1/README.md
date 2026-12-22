# Can comparing ordinary sample means match the local optimal error exponent?

FRL-317 · Revision 1 · Conjecture · Posed 12 Jan 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-317.html)

Exploration › Adaptive experimental design · Two Gaussian arms · Local error exponent

When comparing two noisy actions, learning how often to try each action can matter as much as estimating its reward. Does that advantage survive a final recommendation based just on the two ordinary sample means?

## Formulation

Two arms give independent Gaussian rewards with unknown means and variances. Fix known positive M and c in (0,1), with means in (−M,M) and variances in (c,1/c). Take two initial observations per arm, in label order. Afterward estimate each arm’s variance from all its observations as the empirical second moment minus the squared sample mean, clip the variance to [c,1/c] and take its square root. Sample one arm with probability proportional to these estimated standard deviations. After T pulls recommend the arm with larger ordinary sample mean. Hold the variances fixed and let the means converge to a common interior value with positive gap Δ. For each configuration along the mean path, write p(T,Δ) for the error probability over rewards and allocation randomness.

$$
\liminf_{\Delta\downarrow0}\frac{1}{\Delta^2}\liminf_{T\to\infty}\frac{-\log p(T,\Delta)}{T}\geq\frac{1}{2(\sigma_1+\sigma_2)^2}
$$

Does the lower bound hold for both possible best-arm labels, every fixed pair of admissible variances and every such mean path? Take the budget limit first. Here σ₁ and σ₂ are the true standard deviations. The setup follows the published NA-SA algorithm, including its four initial pulls and clipping of empirical variances. The fixed bounds, mean path and label tie rule specify the local-limit convention.

## What the evidence establishes

- **Kaufmann et al. · Jan 2016** · [Theorem 12 and Gaussian distributions, p. 18](<https://www.jmlr.org/papers/volume17/kaufman16a/kaufman16a.pdf#page=18>) — With variances known, static sampling in proportion to their square roots and ordinary sample means attains the Gaussian error exponent.
- **Kato · Jul 2025** · [Theorem 1, p. 3](<https://iaiai.org/conference/aai2025-proc/pdfs/IIAI-AAI2025-6mCqpKXTrYfFEjgyyyOyrf/993700a735/993700a735.pdf#page=3>) — Theorem 1 reports the matching local rate bound for the augmented inverse-probability weighted recommendation under adaptive Neyman assignment.
- **Kato · Jul 2025** · [Corollary 7, p. 7](<https://iaiai.org/conference/aai2025-proc/pdfs/IIAI-AAI2025-6mCqpKXTrYfFEjgyyyOyrf/993700a735/993700a735.pdf#page=7>) — The local bound for a final inverse-probability weighted estimator without augmentation depends on the second moments of the rewards.
- **Li & Wan · 1 Dec 2026** · [Theorem 1, p. 11](<https://arxiv.org/pdf/2611.41669v2#page=11>) — The study shows zero exponent for consistent procedures tracking a static optimum throughout the unrestricted unknown-variance Gaussian class. Its proof uses alternative variances approaching zero, outside the fixed bounded class here.

A changing variance bound, altered sampling policy, or a limit in which the gap shrinks with the budget changes the question.

## Source

Masahiro Kato · [Neyman Allocation for Two-Armed Gaussian Best-Arm Identification with Unknown Variances](<https://iaiai.org/conference/aai2025-proc/pdfs/IIAI-AAI2025-6mCqpKXTrYfFEjgyyyOyrf/993700a735/993700a735.pdf#page=7>) · IIAI-AAI 2025 · Appendix B, conjecture and definition of NA-SA on pp. 7–8 (printed pp. 741–742); Section II.A on p. 2, p. 7.

[Earlier version of the recommendation conjecture · January 2022 preprint, p. 10 (RS-SA)](<https://arxiv.org/pdf/2201.04469v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-317) · [All questions](../../../README.md)

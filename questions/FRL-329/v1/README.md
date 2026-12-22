# Which action-set geometries allow Thompson sampling to explore efficiently?

FRL-329 · Revision 1 · Open question · Posed 13 Feb 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-329.html)

Exploration › Randomized exploration · Fixed stochastic linear bandits · High-probability regret

The geometry of an action set affects how parameter uncertainty translates into exploration. For which action-set families does ordinary Gaussian Thompson sampling attain the optimal worst-case dependence on dimension?

## Formulation

For each dimension d, fix a known nonempty compact action set X_d in the Euclidean unit ball. An unknown fixed parameter θ has Euclidean norm at most one. At round t the learner chooses x_t in X_d and observes y_t=x_t·θ+ε_t, with independent standard Gaussian noise. Set V_t=I+Σ_{s≤t}x_s x_sᵀ and θ̂_t=V_t⁻¹Σ_{s≤t}x_s y_s. The learner draws independent standard d-dimensional Gaussian g_t and plays a maximizer of x·(θ̂_{t-1}+V_{t-1}⁻¹/²g_t) over X_d, using a fixed measurable tie rule. Its cumulative pseudo-regret R_T sums the mean reward gap to the best action over T rounds.

$$
\Pr\{R_T\le C d\sqrt T[1+\log(dT/\delta)]^k\}\ge1-\delta
$$

Find a necessary and sufficient geometric characterization of families (X_d) admitting positive C and nonnegative k independent of d, T, δ and θ such that this guarantee holds for every positive integer d and T, every allowable parameter θ and every δ in (0,1). The family may determine C and k. The norm bounds, Gaussian observation law, unit regularization and uniform-in-d family convention specify a version of the authors' broader geometric question.

## What the evidence establishes

- **Abeille et al. · 3 Jun 2026** · [Theorem 4.1, Assumptions 4.1–4.2, p. 4–5, p. 6](<https://arxiv.org/pdf/2502.08870v2#page=6>) — The revised Theorem 4.1 states a sufficient condition for absorbing action sets whose squared support functions have a uniformly bounded smoothness-to-strong-convexity ratio. With unit Gaussian noise and regularization, the stated bound consists of terms of order d√T and d² up to logarithms.
- **Hamidi & Bayati · 20 Apr 2023** · [Proposition 3.2 and Corollary 3.2, p. 10](<https://arxiv.org/pdf/2006.06790v3#page=10>) — Three fixed actions can yield linear regret for exponentially many rounds under a mismatched Gaussian prior. The true parameter norm and action normalization in this counterexample differ from the present unit bounds.
- **Zhang et al. · 6 Nov 2026** · [Corollary 3.1, p. 8](<https://arxiv.org/pdf/2502.17175v2#page=8>) — A sequential exploration and commitment policy attains the centered-ellipsoid local minimax expected regret bound O(min(σd√T+d‖θ‖_A,T‖θ‖_A)) with independent subgaussian noise.

Inflating the sampled covariance or changing the action set during play changes the exploration rule or the underlying problem.

## Source

Marc Abeille, David Janz, Ciara Pike-Burke · [When and why randomised exploration works (in linear bandits)](<https://arxiv.org/pdf/2502.08870v2#page=12>) · arXiv 2502.08870v2 · Section 6, conclusion, p. 12.

[Original formulation · February 2025 preprint, p. 11](<https://arxiv.org/pdf/2502.08870v1#page=11>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-329) · [All questions](../../../README.md)

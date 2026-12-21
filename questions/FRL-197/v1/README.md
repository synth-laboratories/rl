# Can averaging remove the penalty for using two learning rates?

FRL-197 · Revision 1 · Open question · Posed 16 Oct 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-197.html)

Optimization › Stochastic approximation · Two constant-rate updates · Fast average squared error

Gradient TD methods can update a value estimate and a faster auxiliary estimate from the same trajectory. Does the fast estimate pay an extra variance cost when the two updates run at very different speeds?

## Formulation

Let x and y subtract α and β times their sampled affine drifts, respectively. Block i has mean drift Jᵢ₁x + Jᵢ₂y + bᵢ and a noise term affine in (x,y). The noise coefficients are bounded and have mean zero under the stationary law of one exogenous, uniformly geometrically mixing chain on a countable space, as in Assumptions 2 and 3. Let −J₂₂ and −(J₁₁−J₁₂J₂₂⁻¹J₂₁) be Hurwitz and let (x*,y*) solve both mean equations. Start with finite fourth moments and use constant steps satisfying both mixing and separation conditions in Assumption 4. Burn in for the deterministic time required in Appendix B.3.1. For clarity, average exactly N consecutive fast iterates after burn-in with weight 1/N each.

$$
\mathbb E\|\bar y_N-y^\star\|_2^2\ \le\ C(\beta^2+N^{-1})
$$

Does one finite C work for all admissible step pairs and all window lengths N≥1 on a fixed instance, including when β²/α grows without bound? The target is the fast component of the joint fixed point.

## What the evidence establishes

- **Kwon et al. · May 2025** · [Theorem 3.5, p. 6](<https://raw.githubusercontent.com/mlresearch/v258/main/assets/kwon25a/kwon25a.pdf#page=6>) — The slow tail average has a step-size-independent coefficient on its inverse-window term. The corresponding fast bound includes an extra β/√α in that coefficient.
- **Kwon et al. · May 2025** · [Theorem 3.3, p. 5](<https://raw.githubusercontent.com/mlresearch/v258/main/assets/kwon25a/kwon25a.pdf#page=5>) — At stationarity the fast iterate has variance at most of order β. This controls fluctuations at a single time.
- **Kaledin et al. · Jul 2020** · [Theorem 2, p. 6](<https://proceedings.mlr.press/v125/kaledin20a/kaledin20a.pdf#page=6>) — For linear updates with Markov noise, last-iterate mean-square errors track the two individual step sizes. The fast error here is relative to its equilibrium at the current slow iterate.
- **Madhusudanarao & Singh · 7 Oct 2026** · [Theorem 3, p. 9](<https://arxiv.org/pdf/2610.10246v1#page=9>) — Under a two-clock coupling assumption, this nonlinear result controls the effect of initialization on the mean of the tail average. Bounding mean-square fluctuations about that mean remains a separate task.

A guarantee for the fast iterate measured against the equilibrium associated with the current slow iterate would use a different error target.

## Source

Jeongyeol Kwon, Luke Dotson, Yudong Chen, Qiaomin Xie · [Two-Timescale Linear Stochastic Approximation: Constant Stepsizes Go a Long Way](<https://raw.githubusercontent.com/mlresearch/v258/main/assets/kwon25a/kwon25a.pdf#page=6>) · AISTATS 2025 · Section 3.3.1, discussion after Theorem 3.5, p. 6.

[Original formulation · October 2024 preprint, p. 7](<https://arxiv.org/pdf/2410.13067v1#page=7>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-197) · [All questions](../../../README.md)

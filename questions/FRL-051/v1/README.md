# Can we learn an expert’s rewards efficiently despite random transitions?

FRL-051 · Revision 1 · Open question · Posed 6 Aug 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-051.html)

Imitation learning › Inverse reinforcement learning · Known stochastic dynamics · Reward parameter error

A player chooses where to move, but the environment decides where the move lands. Can we infer the player’s preferences at the best statistical rate without a costly global search?

## Formulation

Use the tabular case with a finite horizon, known initial law and known stochastic transition tables. The expert maximizes expected total reward plus β times total policy entropy, for known β positive. Its rewards are linear in known d-dimensional features with bounded suffix sums. The true parameter θ lies in a known Euclidean ball. Observe n independent expert trajectories. Let H be the positive definite Hessian of the optimal regularized return at θ.

$$
(\widehat\theta-\theta)^\top H(\widehat\theta-\theta)\le C\,\frac{\beta d}{n}\log(e/\delta)
$$

Can an efficient estimator attain this bound up to logarithmic factors with probability at least one minus δ? Give an explicit polynomial sample threshold. Allow dependence on the horizon, dimensions, norm bounds, β, 1/β and the inverse of the smallest eigenvalue of H in this threshold. Keep the leading constant universal. Specify arithmetic and optimization accuracy. Time should be polynomial in those parameters, the input table sizes, sample size and log(1/δ).

## What the evidence establishes

- **Schlaginhaufen & Kamgarpour · 6 Aug 2026** · [Theorem 4.4, p. 7](<https://arxiv.org/pdf/2605.14599v2#page=7>) — The convex estimator has a finite-sample guarantee with an effective dimension that depends on the trajectory feature covariance.
- **Schlaginhaufen & Kamgarpour · 6 Aug 2026** · [Theorem 4.5, p. 9](<https://arxiv.org/pdf/2605.14599v2#page=9>) — A local minimax lower bound gives the scale βd divided by n at constant confidence, including for stochastic transitions.
- **Schlaginhaufen & Kamgarpour · 6 Aug 2026** · [Proposition D.8 and Remark D.9, p. 33](<https://arxiv.org/pdf/2605.14599v2#page=33>) — For the correctly specified expert, random initial states and transitions can inflate the effective dimension of the convex method. Likelihood has favorable local information, but the sample likelihood objective can be nonconvex.
- **Geng et al. · Aug 2023** · [Theorem 2, continued on p. 7, p. 6](<https://proceedings.mlr.press/v216/geng23a/geng23a.pdf#page=6>) — A finite-sample bound for an aggregated dynamic choice model includes both coverage and approximation costs. The parameter loss is Euclidean.
- **van der Laan et al. · 19 Nov 2026** · [Theorem S3 and Section 8 on p. 22, p. 30](<https://arxiv.org/pdf/2512.24407v3#page=30>) — The asymptotic guarantee for coefficients of a normalized reward model concerns time-homogeneous discounted decisions. The authors identify finite horizons as a further direction.
- **Villin et al. · 2 Nov 2026** · [Equation 3 and Lemma 3.1, p. 4](<https://arxiv.org/pdf/2611.03296v1#page=4>) — The confidence sequence in the active setting still depends on the covariance of the projected trajectory features. The learner there can also vary the dynamics.

The loss measures recovery of the reward parameter in the intrinsic Hessian norm. A policy imitation bound alone would leave this target unresolved. The issue is whether the leading term can avoid an extra factor from the variance of the environment.

## Source

Andreas Schlaginhaufen, Maryam Kamgarpour · [Fast Rates for Inverse Reinforcement Learning](<https://arxiv.org/pdf/2605.14599v2#page=9>) · arXiv 2605.14599v2 · Section 4.4, after Theorem 4.5, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-051) · [All questions](../../../README.md)

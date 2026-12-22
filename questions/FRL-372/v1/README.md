# Can exact Thompson sampling attain near-square-root regret for changing convex losses on an interval?

FRL-372 · Revision 1 · Open question · Posed 23 Feb 2015 · [FrontierRL](https://frontierrltheory.com/questions/frl-372.html)

Exploration › Bayesian convex bandits · Changing convex losses · Bayesian regret

A posterior over the entire future loss sequence identifies a distribution over possible best fixed actions. Can sampling from that distribution alone achieve near-optimal regret when the convex loss changes every round?

## Formulation

Let K = [0,1] and F be the class of convex 1-Lipschitz functions from K to [0,1] with the Borel σ-algebra for the uniform norm. The environment draws a hidden sequence (f₁,…,fₙ) from any known joint prior ξ on Fⁿ before play. Losses may vary over time and be correlated. At each round t the learner draws a fresh sequence (g₁,…,gₙ) from the posterior given previous actions and observations, plays the leftmost minimizer Xₜ of Σₛgₛ(x) over K, and observes the exact loss fₜ(Xₜ). Regret compares cumulative loss with that of the best fixed action in hindsight, averaging over the prior and the learner.

$$
\sup_{\xi}\mathbb E\!\left[\sum_{t=1}^n f_t(X_t)-\min_{x\in K}\sum_{t=1}^n f_t(x)\right]=\widetilde O(\sqrt n)
$$

Is there a universal bound uniform over all joint priors ξ and horizons n, with at most polylogarithmic factors in n? The bounded Lipschitz class comes from the paper’s standing model. Choosing the leftmost minimizer is an editorial convention. The cumulative sampled loss uses all n rounds, as specified in Section 6 and the original 2015 question. Appendix C(b) instead prints the upper index t.

## What the evidence establishes

- **Bubeck et al. · Jul 2015** · [Discussion, following Theorem 1 on p. 2, p. 11](<https://proceedings.mlr.press/v40/Bubeck15a.pdf#page=11>) — A modified posterior sampling algorithm yields Bayesian regret of order square root of n up to logarithmic factors. The authors originally asked if removing the modification preserves that rate.
- **Bakhtiari et al. · 2 Jul 2025** · [Theorem 4, p. 5](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/bakhtiari25a/bakhtiari25a.pdf#page=5>) — Exact Thompson sampling attains near-square-root Bayesian regret for one fixed unknown convex loss with stochastic feedback.
- **Bakhtiari et al. · 2 Jul 2025** · [Appendix C, item (b), p. 17](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/bakhtiari25a/bakhtiari25a.pdf#page=17>) — An unbounded adversarial information ratio prevents the use of the stationary proof technique for this question.
- **Gao & Gao · 14 Dec 2026** · [Theorem 1.1, p. 2](<https://arxiv.org/pdf/2612.22929v1#page=2>) — The December 2026 preprint reports a sharp minimax rate of order the square root of n log(2n) over all policies. Its exact-feedback lower bound uses quadratic losses with slopes at most one-half. Its upper bound uses a separate posterior-based policy.

Choosing a minimizer of just the round’s sampled loss can incur linear regret, as shown in Appendix C, pp. 16–17.

## Source

Alireza Bakhtiari, Tor Lattimore, Csaba Szepesvári · [Thompson Sampling for Bandit Convex Optimisation](<https://raw.githubusercontent.com/mlresearch/v291/main/assets/bakhtiari25a/bakhtiari25a.pdf#page=17>) · COLT 2025, PMLR 291 · Appendix C, item (b), pp. 16–17, and Section 6, p. 12, p. 17.

[Original question, 2015 preprint, p. 15](<https://arxiv.org/pdf/1502.06398v1#page=15>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-372) · [All questions](../../../README.md)

# Does a polynomial warm start make Thompson sampling incentive compatible?

FRL-542 · Revision 1 · Open question · Adapted from the formulation of 12 Jun 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-542.html)

Learning theory › Bandit theory and incentives · Incentivized Bernoulli bandits with independent priors · Per-arm sample count for exact Bayesian incentive compatibility

A platform can recommend Thompson sampling actions once it has observed enough rewards. How many observations of each arm ensure that every later recommendation is worth following?

## Formulation

Fix K≥2 independent priors Pᵢ on [0,1] for the means μᵢ of K Bernoulli arms. Rewards are conditionally independent given the mean vector. The planner and agents know the product prior. Assume the smallest prior variance σ² is positive and pairwise non-dominance, meaning the probability that μⱼ falls strictly below the prior mean of arm i is positive for each i≠j. One new risk-neutral agent arrives each round and sees their round number and arm recommendation. The planner observes earlier choices and rewards. Agents know the recommendation protocol. A round is Bayesian incentive compatible if, conditional on any recommendation with positive probability and on previous agents following their recommendations, no alternate arm has larger expected reward. The planner uses a Bayesian incentive-compatible data-collection protocol up to a deterministic time T₀ fixed in advance. Order arms by nonincreasing prior means, fixing ties in advance. In each later round the planner draws a fresh mean vector from the exact posterior given the full observed history and recommends its best arm, breaking ties by smallest index.

$$
N_{\mathrm{suff}}(P_1,\ldots,P_K)\le \left\lceil C_K\sigma^{-p_K}\right\rceil
$$

Let N_suff be the least nonnegative integer N such that every incentive-compatible warm start collecting at least N samples per arm almost surely by its fixed end time makes Thompson sampling incentive compatible at every later round. Quantify over all deterministic end times. For each fixed K do finite positive constants Cₖ and pₖ work for all eligible priors? This specifies the question as a uniform sufficient threshold.

## What the evidence establishes

- **Sellke & Slivkins · 12 Jun 2022** · [Theorem 4.1, equation (4.1), and Corollaries 4.5–4.6 on p. 11, p. 10](<https://arxiv.org/pdf/2002.00558v6#page=10>) — A sufficient count depends on the smallest prior expected positive pairwise gap and the smallest chance an arm is best. Restricted prior families also give bounds on the dependence on K.
- **Sellke & Slivkins · 12 Jun 2022** · [Theorem 4.7 and Lemma 4.9 on p. 13, p. 11](<https://arxiv.org/pdf/2002.00558v6#page=11>) — If all prior mean rewards are identical, no warm start is needed. For independent priors, the incentive inequalities persist once they hold along a Thompson sampling phase.
- **Sellke & Slivkins · 12 Jun 2022** · [Appendix C.1, Proposition C.4, p. 38](<https://arxiv.org/pdf/2002.00558v6#page=38>) — A two-arm instance requires time growing as the inverse of its uncertainty scale before switching to Thompson sampling. One arm has a degenerate prior, which puts the result at zero minimum variance.
- **Kalvit et al. · 20 Feb 2024** · [Corollary 3, equation (8), pp. 13–14, p. 13](<https://arxiv.org/pdf/2402.13338v1#page=13>) — The homogeneous-agent result accommodates correlated priors with a sufficient count in terms of conditional gaps and recommendation probabilities. The sufficient count retains those additional prior parameters.

The target counts observations supplied to exact Thompson sampling. Total rounds taken to acquire those observations, Bayesian regret during acquisition, approximate incentive compatibility, and data-dependent switch times pose different requirements.

## Source

Mark Sellke, Aleksandrs Slivkins · [The Price of Incentivizing Exploration: A Characterization via Thompson Sampling and Sample Complexity](<https://arxiv.org/pdf/2002.00558v6#page=7>) · arXiv 2002.00558v6 · Operations Research 71(5), 2023 · Section 1, Open questions, first question, with the model in Section 3 and Theorem 4.1 on p. 10, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-542) · [All questions](../../../README.md)

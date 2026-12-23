# Can incentive-compatible exploration sample every arm at polynomial regret?

FRL-543 · Revision 1 · Open question · Adapted from the formulation of 12 Jun 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-543.html)

Learning theory › Bandit theory and incentives · Incentivized Bernoulli bandits with independent priors · Bayesian cumulative regret to sample all arms

It can take many rounds to persuade self-interested agents to try every arm. How much cumulative reward must the planner actually give up during that exploration?

## Formulation

Fix K≥2 Bernoulli arms whose means μᵢ are drawn independently from laws Pᵢ on [0,1]. Conditional on the means, rewards are independent. Let σ² be the minimum prior variance and assume it is positive. For every pair i ≠ j there is positive probability that μⱼ falls strictly below the prior mean of arm i. This version also excludes priors supported on {x,1} for any x strictly below one, following the restriction in the authors’ exploration criterion. The planner and agents share the product prior. Each round a fresh risk-neutral agent knows the round number and the recommendation protocol, sees only the recommended arm, and chooses an arm. The planner sees all preceding arms and rewards. A protocol is Bayesian incentive compatible if at every round, conditional on any recommendation with positive probability and on prior agents following recommendations, following the recommendation maximizes the current agent’s expected reward. Evaluate regret when agents follow recommendations. A sampling protocol chooses a finite deterministic horizon T₀ from the prior and must collect at least one reward from every arm almost surely by T₀.

$$
\mathbb E\!\left[\sum_{t=1}^{T_0}\big(\max_{i\in[K]}\mu_i-\mu_{A_t}\big)\right]\le C_K\sigma^{-p_K}
$$

For each fixed K, do finite constants Cₖ and pₖ exist such that every eligible prior permits a Bayesian incentive-compatible sampling protocol satisfying the displayed regret bound? The expectation includes the sampled means, reward noise, and the planner’s randomization. The cap T₀ may depend on the full prior.

## What the evidence establishes

- **Sellke & Slivkins · 12 Jun 2022** · [Theorem 5.6 and Theorem 8.1 on p. 25, p. 19](<https://arxiv.org/pdf/2002.00558v6#page=19>) — The authors give a Bayesian incentive-compatible algorithm that collects the required observations by a fixed time. Its time bound involves prior-specific probabilities and expected gaps.
- **Sellke & Slivkins · 12 Jun 2022** · [Theorem 6.1, Remark 6.2, and Corollary 6.7 on p. 23, p. 20](<https://arxiv.org/pdf/2002.00558v6#page=20>) — A lower bound on the deterministic number of rounds for collecting one sample can grow exponentially even with two Beta-prior arms. Remark 6.2 explains the limitation of that bound for Bayesian regret.
- **Mansour et al. · 2 May 2019** · [Theorems 5.1–5.2, pp. 20–21, p. 20](<https://arxiv.org/pdf/1502.04147v7#page=20>) — A black-box reduction attains incentive compatibility and regret guarantees with prior-dependent sampling and slowdown constants. The bounds retain dependence on additional probability and gap parameters of the prior.

Regret includes every round through the fixed deadline, even when all arms have been sampled earlier. The bound concerns reward lost while collecting the data. The completion deadline itself may grow faster than any polynomial in 1/σ.

## Source

Mark Sellke, Aleksandrs Slivkins · [The Price of Incentivizing Exploration: A Characterization via Thompson Sampling and Sample Complexity](<https://arxiv.org/pdf/2002.00558v6#page=7>) · arXiv 2002.00558v6 · Operations Research 71(5), 2023 · Section 1, Open questions, second question, with Section 3 and Section 6.1, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-543) · [All questions](../../../README.md)

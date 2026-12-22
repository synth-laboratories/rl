# Can ordinary posterior sampling attain minimax Bayesian regret from the first episode?

FRL-331 · Revision 1 · Open question · Posed 27 Sept 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-331.html)

Exploration › Bayesian exploration · Episodic tabular MDP · Bayesian cumulative regret

A recent analysis gives the leading minimax Bayesian regret rate for sampling one posterior model per episode, even under an arbitrary correlated prior. A polynomial additive term may still matter during training.

## Formulation

Consider a finite MDP with S states, A actions, H stages per episode and a fixed known initial state s₁. For each stage and state-action pair the model specifies a joint law of the reward in [0,1] and the next state. Draw the model M from a known arbitrary joint prior ρ over these laws, with dependence across all rows and stages allowed. Conditional on M, interaction produces fresh draws from its fixed row laws. At episode k, ordinary posterior sampling draws one entire model exactly from the posterior given the complete preceding history, with fresh independent sampling randomness. It executes a deterministic time-dependent Markov policy πₖ optimal in the sampled model, with a fixed tie rule. BRegρ(K) is the expectation of the sum of the optimal expected return minus the expected return of πₖ in M from s₁, averaging over the true model, posterior draws and trajectories.

$$
\operatorname{BReg}_{\rho}(K)\le\widetilde O\!\left(\min\{HK,\sqrt{SAH^3K}\}\right)
$$

Can the displayed upper bound hold uniformly over all such priors and all positive integer S, A, H and K? The notation conceals only logarithms of these dimensions and the episode count, with constants independent of the prior. The authors ask whether their tabular Bayesian bound can be sharpened by removing the polynomial correction.

## What the evidence establishes

- **Goo & Hong · 27 Sept 2026** · [Theorem 3.1, p. 5](<https://arxiv.org/pdf/2609.33246v1#page=5>) — The September 2026 preprint gives a leading term of order √(SAH³K) with an additive term of order S²AH², both up to logarithms, for arbitrary joint priors.
- **Domingues et al. · Mar 2021** · [Theorem 9, and Theorem 12 on p. 20, p. 12](<https://proceedings.mlr.press/v132/domingues21a/domingues21a.pdf#page=12>) — Theorem 9 gives the worst-case expected regret lower rate √(SAH³K) under its state, action and horizon assumptions for K at least HSA. Theorem 12 relaxes the tree assumptions and covers a wider parameter range.
- **Zhang et al. · 29 Apr 2025** · [Theorem 1, p. 5](<https://arxiv.org/pdf/2307.13586v4#page=5>) — Monotonic value propagation attains the full-range rate with high probability using optimistic updates to a learned transition model. Its setting has independently sampled initial states and conditionally independent reward and next-state observations.
- **Tiapkin et al. · Dec 2022** · [Theorem 3.1 and p. 6 discussion, p. 5](<https://proceedings.neurips.cc/paper_files/paper/2022/file/45e15bae91a6f213d45e203b8a29be48-Paper-Conference.pdf#page=5>) — Optimistic posterior sampling obtains a high-probability minimax leading term with several samples from inflated posteriors and a polynomial correction.

The bound concerns a single exact posterior draw and exact planning under the same prior used to draw the environment. A fixed-environment frequentist guarantee is a separate target.

## Source

Taewon Goo, Kihyuk Hong · [Minimax-Optimality of Posterior Sampling for Reinforcement Learning](<https://arxiv.org/pdf/2609.33246v1#page=5>) · arXiv 2609.33246v1 · Section 3.1, All-K comparison after Theorem 3.1, and Section 7 on p. 13, p. 5.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-331) · [All questions](../../../README.md)

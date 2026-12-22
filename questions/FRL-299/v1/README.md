# Can shared controller weights learn at an inverse-linear rate?

FRL-299 · Revision 1 · Conjecture · Posed 3 Jul 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-299.html)

Optimization › Policy gradient rates · Shared controller weights · Discounted return gap

A policy can combine several controllers by drawing one at each action step. Can gradient ascent quickly find the best mixture when the same weights apply in every state?

## Formulation

In a finite discounted MDP with rewards in [0,1], fix M stationary base controllers Kₘ. At each environment step, πθ draws m from pθ = softmax(θ) and applies Kₘ at the current state. Use one full-support initial law μ. Let V* be the maximum discounted value under μ over the closed simplex of shared weights. Assume some maximizing mixture p* satisfies Assumption I.7. For every state s and every finite θ, the mean of Q under m drawn from p* and then an action drawn from Kₘ at s is at least Vπθ(s), where Q is the action value under πθ. Start with all logits equal. Apply Algorithm 1 with the exact gradient of Vπθ(μ) and step size (1−γ)²/(7γ²+4γ+5).

$$
V^*(\mu)-V^{\pi_{\theta_t}}(\mu)=O(t^{-1})
$$

Does the displayed gap bound hold on every eligible instance for all iterations t ≥ 1? The constant may depend on the instance. The shared full-support start law specializes the training and evaluation laws in the ICML formulation. The authors earlier conjectured positivity of the support-weight factor in their rate bound, then explicitly conjectured the inverse-linear value rate in the 2022 version.

## What the evidence establishes

- **Zaki et al. · Jul 2022** · [Theorem 4.2 and Assumptions I.6–I.7 on p. 37, p. 5](<https://proceedings.mlr.press/v162/zaki22a/zaki22a.pdf#page=5>) — The value-gap bound is proportional to 1/(t cₜ²), where cₜ is the smallest probability assigned through iteration t to any controller in the support of a chosen optimal mixture. The appendix states the statewise advantage assumption.
- **Zaki et al. · Jul 2022** · [Section 4, Bandit-over-Bandits, p. 6](<https://proceedings.mlr.press/v162/zaki22a/zaki22a.pdf#page=6>) — When the environment has one state, the same softmax method attains an inverse-linear iteration rate with quadratic dependence on the number of controllers.
- **Mei et al. · 2 Jun 2022** · [Section 4.1.2, Theorem 4, p. 6](<https://arxiv.org/pdf/2005.06392v3#page=6>) — Fully tabular softmax policy gradient has an inverse-linear value rate. Separate logits at each state allow a uniform positive lower bound on the relevant optimal action probabilities.
- **Lin et al. · 6 May 2025** · [Section 5.4, Theorem 10, p. 16](<https://arxiv.org/pdf/2505.03155v1#page=16>) — Stochastic linear softmax policy gradient achieves an inverse-linear expected error in bandits with the stated feature geometry and an instance-dependent step size.
- **Zaki et al. · 3 Jul 2021** · [Section 6.1 discussion of the support-weight factor and Theorem 5.1 on p. 10, p. 13](<https://arxiv.org/pdf/2102.08201v3#page=13>) — The earlier preprint already states the support-weight-dependent convergence bound for the same step size. Its July revision explicitly conjectures that the minimum support weight over training stays positive, based on the reported experiments.

Separate weights at each state yield a tabular controller-selection policy and permit policies outside the shared mixture class.

## Source

Mohammadi Zaki, Avinash Mohan, Aditya Gopalan, Shie Mannor · [Actor-Critic based Improper Reinforcement Learning](<https://proceedings.mlr.press/v162/zaki22a/zaki22a.pdf#page=6>) · ICML 2022 · Section 4, discussion following Theorem 4.2, p. 6.

[Earlier positivity conjecture · July 2021 preprint, p. 13](<https://arxiv.org/pdf/2102.08201v3#page=13>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-299) · [All questions](../../../README.md)

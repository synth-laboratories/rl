# Can momentum achieve a clean inverse-square learning curve?

FRL-300 · Revision 1 · Open question · Posed 18 Oct 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-300.html)

Optimization › Policy gradient acceleration · Exact tabular softmax · Last-iterate value gap

Nesterov momentum can speed up exact policy gradient. Can the same update reach the optimum at an inverse-square rate without a logarithmic penalty?

## Formulation

Take a finite discounted MDP with γ in [0,1), rewards in [0,1] and a unique optimal action at every state. Use tabular softmax and any finite logits θ₀ = ω₀. Fix a training start law μ with full support that gives different returns to any two deterministic policies with different state-value vectors. At iteration t, take an exact Euclidean gradient step on the unregularized return from μ, starting at ωₜ₋₁, with step size t(1−γ)³/[16(t+1)] to obtain θₜ. Extrapolate from θₜ by adding (t−1)/(t+2) times (θₜ−θₜ₋₁). Set ωₜ to the extrapolated logits if their exact return from μ is at least the return at θₜ. Otherwise set ωₜ = θₜ.

$$
V^*(\rho)-V^{\pi_{\theta_t}}(\rho)=O(t^{-2})\quad(t\to\infty)
$$

Does this bound hold for every such MDP, training start law μ and finite initialization, evaluated from any start law ρ? The constant may depend on the instance, the two start laws and the initialization. The gap is for the policy just after the gradient step.

## What the evidence establishes

- **Chen et al. · 18 Oct 2023** · [Theorem 2, Eqs. (12)–(13), and Remark 9, p. 8](<https://arxiv.org/pdf/2310.11897v1#page=8>) — For this schedule the bound gives a last-iterate gap of order (log t)²/t² after an instance-dependent time.
- **Chen et al. · Jul 2024** · [Theorem 2 and Remark 9, p. 7](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/chen24t/chen24t.pdf#page=7>) — The ICML version retains the same update, the specified step sizes and the squared logarithm. It states the guarantee almost surely for a training start law drawn uniformly from the simplex.
- **Mei et al. · 2 Jun 2022** · [Theorem 4, p. 6](<https://arxiv.org/pdf/2005.06392v3#page=6>) — Ordinary exact softmax policy gradient with a fixed small step reaches an inverse-linear value gap in discounted tabular MDPs under a positive training start law.
- **Wang et al. · 14 Oct 2026** · [Lemma 4.1 and Theorem 4.2, p. 5](<https://arxiv.org/pdf/2610.20413v1#page=5>) — For a bandit with a Kullback–Leibler penalty, an exponential moving average of exact natural gradients can strictly improve return at a fixed iteration. The result concerns that momentum rule and regularized objective.
- **Chen et al. · Jul 2024** · [Theorem 3, pp. 7–8, p. 7](<https://raw.githubusercontent.com/mlresearch/v235/main/assets/chen24t/chen24t.pdf#page=7>) — The same paper obtains geometric convergence with a modified accelerated policy gradient update. Its gradient step sizes grow exponentially and the step is clipped coordinate by coordinate. The theorem requires specific growth and clipping parameters and holds almost surely for a uniformly drawn training start law.

A different momentum rule, a growing gradient step or estimates of the gradient from trajectories change the iteration being analyzed.

## Source

Yen-Ju Chen, Nai-Chieh Huang, Ping-Chun Hsieh · [Accelerated Policy Gradient: On the Nesterov Momentum for Reinforcement Learning](<https://arxiv.org/pdf/2310.11897v1#page=10>) · arXiv 2310.11897v1 · Section 7, question (i), with Algorithm 2 on p. 5 and Theorem 2 on pp. 7–8., p. 10.

[Original general-MDP formulation · October 2023 arXiv v1, p. 10](<https://arxiv.org/pdf/2310.11897v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-300) · [All questions](../../../README.md)

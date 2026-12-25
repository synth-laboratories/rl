# What geometric conditions characterize sublinear regret for online optimization of piecewise-Lipschitz functions under bandit feedback?

FRL-639 · Revision 1 · Open question · Adapted from the formulation of Jul 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-639.html)

Learning theory › Piecewise-Lipschitz online optimization · Data-driven algorithm design · Minimax regret and dispersion

Online data-driven algorithm design optimizes piecewise-Lipschitz utilities with algebraic discontinuity boundaries, where uniform β-dispersion suffices for sublinear full-information regret. What weaker geometric conditions are necessary and sufficient, and what is the minimax bandit regret in high dimension?

## Formulation

Let Θ ⊂ R^p be a compact parameter space. Over T rounds, an adversary selects bounded utility functions u_1, …, u_T from Θ to [0, H] that are piecewise L-Lipschitz off at most K algebraic or hyperplane discontinuity boundaries B_t. At each round t the learner selects θ_t in Θ, obtains utility u_t(θ_t), and observes either full information or only the scalar bandit utility u_t(θ_t). Dispersion parameter β controls how many discontinuity sets B_t can intersect any ball of radius w.

$$
R_T := \sup_{\theta\in\Theta}\sum_{t=1}^{T} u_t(\theta) - \mathbb{E}\!\left[\sum_{t=1}^{T} u_t(\theta_t)\right] = o(T)\quad \text{or}\quad \widetilde{O}\bigl(T^{1-\beta}\bigr).
$$

Characterize necessary and sufficient geometric or anti-concentration conditions (relaxing uniform β-dispersion) on discontinuity boundaries {B_t} for sublinear regret in online piecewise-Lipschitz optimization, and determine the tight minimax regret exponent under bandit feedback in dimension p without exponential-in-p discretization.

## What the evidence establishes

- **Balcan et al. · Jul 2026** · [Section 2, Open Questions, pp. 2–4, p. 2](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/balcan26a/balcan26a.pdf#page=2>) — Formulates invited COLT 2026 open questions on extending anti-concentration and dispersion criteria for piecewise-Lipschitz online optimization and data-driven algorithm design.
- **Bacchiocchi et al. · 20 Jul 2026** · [Theorem 1.1, p. 5, and Section 3.1, pp. 10–11, p. 10](<https://arxiv.org/pdf/2503.01701v2#page=10>) — Demonstrates sharp square-root regret for structured piecewise-linear utilities with monotone jumps in contract design, underscoring how discontinuity geometry controls learnability.

Worst-case undispersed adversarial thresholds incur Ω(T) regret even in one dimension and are excluded. Continuous globally Lipschitz bandits without jump discontinuities already have known zooming rates.

## Source

Maria-Florina Balcan, Wesley Pegden, Dravyansh Sharma · [Invited Open Problem: Online Optimization of Piecewise-Lipschitz Functions with Applications to Data-Driven Algorithm Design](<https://raw.githubusercontent.com/mlresearch/v336/main/assets/balcan26a/balcan26a.pdf#page=2>) · COLT 2026 · PMLR 336 · Section 2, pp. 2–4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-639) · [All questions](../../../README.md)

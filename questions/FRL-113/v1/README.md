# Can mixing give a fourth-power bound for synchronous Q-learning?

FRL-113 · Revision 1 · Open question · Posed 10 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-113.html)

Optimization › Average-reward learning · Mixing regularization · Span accuracy

Mixing can make the updates of average-reward Q-learning forget where they started. The authors ask whether the time scale set by mixing can play the same role as the discount horizon in the fourth-power sample bound.

## Formulation

In a finite average-reward MDP with known deterministic rewards in [0,1], a supplied full-support policy μ gives a common m-step state minorization of mass βₘ, with full support from every initial state–action pair. The closed strongly convex regularizer Ω admits μ, has the same minimum at every state and uses a fixed positive temperature. Its greedy policies dominate γΩ(R)μ on action span at most R, with positive γΩ(R) at finite R. Start at Q₀=0 and let e₀ be its span error from the differential optimum Q*Ω. Set β̃=βₘγΩ(sp_action(Q*Ω)+2e₀)^(m−1) and H_eff=m/β̃. Every sweep draws one independent next state per pair, takes one regularized Bellman update with a scalar step size, then subtracts the table mean.

$$
N=\widetilde O\bigl(|S||A|H_{\rm eff}^4/\varepsilon^2\bigr)\quad\text{for}\quad \|Q_T-Q^*_{\Omega}\|_{\rm sp}\le\varepsilon
$$

Can a step-size schedule attain this uniform transition budget with probability at least 1−δ? The benchmark allows tuning with tight certificates for a lower bound on β̃ and an upper bound on the target span, each within a constant factor. This tuning convention and the use of the paper’s one-step reward and initialization conditions at general m specify the rate question. The displayed bound suppresses logarithms.

## What the evidence establishes

- **Roger et al. · 19 Nov 2026** · [Theorem 1 and Corollary H.4 on p. 49, p. 6](<https://arxiv.org/pdf/2610.14988v2#page=6>) — The synchronous bound scales as |S||A| m⁴ times the squared noise bound divided by β̃³ε² up to logs. At one-step mixing, the authors obtain fifth-power dependence after charging the possible growth of the differential-value span.
- **Li et al. · 17 Mar 2023** · [Theorem 2, p. 9](<https://arxiv.org/pdf/2102.06548v4#page=9>) — Synchronous tabular Q-learning with exponential discounting admits a fourth-power effective-horizon bound in the maximum absolute error for discounted Q-values.
- **Akbaş et al. · 11 Oct 2026** · [Theorem 5.5, p. 24](<https://arxiv.org/pdf/2610.15871v1#page=24>) — At a fixed population, one-step-minorized entropy regularization gives a synchronous mean-square span bound. Its leading term includes the cube of the inverse minorization mass times the squared target span.
- **Saha et al. · 15 Dec 2026** · [Theorems 5.1–5.2 and comparison on p. 10, p. 9](<https://arxiv.org/pdf/2610.20347v2#page=9>) — Synchronous average-reward Q-learning with options has mean-square convergence using an explicitly multistep estimator. The primitive-action specialization retains that estimator and targets an unregularized optimum.

The target is the fixed-temperature regularized action-value function, with synchronized generative draws from every state–action pair.

## Source

Julien Roger, Sam Bodmer, Jian Qian, Benjamin Riviere · [Mixing Regularization for Average-Reward Q-Learning and Q-Planning](<https://arxiv.org/pdf/2610.14988v2#page=10>) · arXiv 2610.14988v2 · Section 7, Discussion and Limitations, p. 10.

[Original formulation · October 2026 preprint, p. 10](<https://arxiv.org/pdf/2610.14988v1#page=10>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-113) · [All questions](../../../README.md)

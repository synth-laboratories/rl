# When do target networks alone (η = 0) overcome the deadly triad, is the truncated projected Bellman fixed point unique, and can finite-sample DQN converge without Bellman completeness?

FRL-828 · Revision 1 · Open question · Adapted from the formulation of 21 Jan 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-828.html)

Optimization › Target networks, deadly triad and nonlinear DQN · Off-policy bootstrapped linear and neural Q-learning with target networks · Minimal ridge η_min = 0, truncated Bellman uniqueness and completeness-free DQN

Target networks stabilize off-policy linear TD and Q-learning when paired with sufficiently strong ridge regularization (η strictly positive) or value truncation, yet empirical convergence persists at η = 0, truncated projected Bellman fixed-point uniqueness remains unproved, and neural DQN bounds still require Bellman completeness plus exact non-convex ERM oracles.

## Formulation

Consider off-policy Q-learning and TD with linear or neural approximation f_θ under the deadly triad (off-policy Markovian sampling, bootstrapping, and function approximation). Zhang, Yao, and Whiteson pair a Polyak-averaged target network with ridge penalty η ≥ 0, proving stability only for sufficiently large η. Chen, Clarke, and Maguluri remove ridge regularization via periodic hard target copies θ̂_{t+1} = θ_{t,K} and value truncation ⌈·⌉_r, establishing a finite-sample ball around Q* without proving uniqueness or almost-sure convergence to a fixed point of the truncated projected Bellman equation Q = ⌈Proj_W H(Q)⌉_r.

$$
\eta_{\min}(\Phi,P,\pi_b,\gamma)=0,\qquad \bar{Q}=\lceil\mathrm{Proj}_W H(\bar{Q})\rceil_r\ \text{unique with }\hat{Q}_T\to\bar{Q}\ \mathrm{a.s.}
$$

First, what is the minimal ridge threshold η_min(Φ, P, π_b, γ) for target-network off-policy linear TD and Q-learning, and under what necessary and sufficient conditions does pure target networking (η = 0) suffice? Second, under what conditions is the truncated projected Bellman fixed point Q̄ = ⌈Proj_W H(Q̄)⌉_r unique with almost-sure convergence Q̂_T → Q̄? Third, can SGD-inner-loop finite-sample neural DQN converge without assuming Bellman completeness or an exact non-convex regression oracle?

## What the evidence establishes

- **Fan et al. · 24 Feb 2020** · [Section 4, p. 12, p. 12](<https://arxiv.org/pdf/1901.00137v3#page=12>) — Proves finite-sample convergence for neural fitted Q-iteration (a simplified DQN) under both Bellman completeness of the neural class and an exact non-convex ERM oracle.
- **Zhang et al. · 29 Sept 2023** · [Theorems 1–3 and Section 7, pp. 8–9, p. 8](<https://arxiv.org/pdf/2101.08862v10#page=8>) — Proves almost-sure convergence of off-policy linear TD and Q-learning with a target network plus ridge regularization η strictly positive, explicitly leaving how small η can be and when η = 0 suffices as open.
- **Chen et al. · 3 May 2022** · [Theorem 3.1, p. 12, and Appendix D.1–D.2, Equation (17) and Algorithm 5, pp. 20–21, p. 20](<https://arxiv.org/pdf/2203.02628v2#page=20>) — Removes negative-drift assumptions via periodic target networks and truncation to obtain Õ(ε^(−2)) MSE ball bounds, explicitly leaving uniqueness and asymptotic convergence of Equation (17) and nonlinear DQN open.
- **Fellows et al. · 11 Aug 2023** · [Section 7.2, p. 9, p. 9](<https://arxiv.org/pdf/2302.12537v3#page=9>) — Explains target-network stabilization of linear and smooth TD through Jacobian conditioning via Partially Fitted Policy Evaluation, leaving momentum target updates and nonlinear control open.

Ridge-biased stability theorems requiring η strictly positive, finite-sample error-ball bounds without asymptotic fixed-point uniqueness, or neural FQI analyses relying on Bellman completeness and exact non-convex ERM oracles do not settle pure target-network stability, truncated Bellman uniqueness, or practical DQN convergence.

## Source

Shangtong Zhang, Hengshuai Yao, Shimon Whiteson · [Breaking the Deadly Triad with a Target Network](<https://arxiv.org/pdf/2101.08862v10#page=8>) · ICML 2021 · arXiv 2101.08862v10 · Section 7, Discussion and Related Work, pp. 8–9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-828) · [All questions](../../../README.md)

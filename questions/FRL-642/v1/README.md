# Can model-free continuous-time q-learning achieve non-asymptotic sublinear regret on general nonlinear controlled diffusions?

FRL-642 · Revision 1 · Open question · Adapted from the formulation of 22 Nov 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-642.html)

Exploration › Continuous-time RL · Nonlinear controlled diffusions · Episodic regret and mesh order

Continuous-time episodic RL achieves logarithmic or square-root regret for linear-quadratic diffusions, while Jia and Zhou's martingale q-learning characterizes optimal relaxed policies for general nonlinear diffusions without finite-sample guarantees. Can model-free continuous-time RL achieve non-asymptotic sublinear regret with explicit time-mesh complexity on nonlinear diffusions?

## Formulation

Consider an episodic continuous-time nonlinear Itô diffusion dX_t = b(t, X_t, u_t) dt + σ(t, X_t, u_t) dW_t on [0, T] with unknown smooth Lipschitz drift b, unknown uniformly elliptic volatility σ, and running and terminal rewards r, h belonging to a parametric or RKHS class of effective dimension d_eff. Over N episodes executed on a discrete time mesh of step size Δt = T/M, a model-free learner chooses piecewise-constant exploratory controls without estimating (b, σ) directly and accumulates regret Reg(N, Δt) = ∑_{n=1}^N (V^*(0, x_0) − V^{π_n}(0, x_0)).

$$
\mathrm{Reg}(N, \Delta t) \le \widetilde{O}\!\left(\operatorname{poly}(d_{\mathrm{eff}}, T)\bigl(N^{\alpha} + N(\Delta t)^{\beta}\bigr)\right),\qquad \alpha < 1,\ \beta > 0.
$$

For general nonlinear uniformly elliptic diffusions in a bounded-complexity function class, does there exist a model-free continuous-time RL algorithm (such as martingale q-learning or exploratory HJB policy iteration) guaranteeing a non-asymptotic sublinear regret bound with α less than 1 (ideally α = 1/2) and sharp mesh-discretization exponent β?

## What the evidence establishes

- **Basei et al. · 27 Jun 2020** · [Theorem 2, p. 12, and Section 6, p. 17, p. 12](<https://arxiv.org/pdf/2006.15316v1#page=12>) — Establishes logarithmic episodic regret for continuous-time linear-quadratic RL and shows naive discrete-time reductions can incur linear regret.
- **Jia & Zhou · 22 Nov 2021** · [Section 6, p. 31, p. 31](<https://arxiv.org/pdf/2111.11232v1#page=31>) — Develops continuous-time policy gradient and actor-critic theory for general diffusions while explicitly noting non-asymptotic episodic regret bounds remain wide open.
- **Jia & Zhou · 2 Jul 2022** · [Sections 3–4, pp. 10–12, p. 12](<https://arxiv.org/pdf/2207.00713v1#page=12>) — Introduces the continuous-time little-q function and martingale orthogonality conditions for model-free q-learning without non-asymptotic regret or mesh-error rates.
- **Huang et al. · 17 Sept 2025** · [Theorem 4.2, p. 15, p. 15](<https://yiliehuang.github.io/files/LQ_SICON_2025.pdf#page=15>) — Proves model-free sublinear regret for state-and-control-dependent continuous-time LQ diffusions, leaving general nonlinear function approximation open.

Linear-quadratic controlled diffusions where the HJB equation reduces to finite-dimensional Riccati ODEs are excluded. Purely asymptotic consistency proofs assuming exact continuous trajectories do not settle the question.

## Source

Yanwei Jia, Xun Yu Zhou · [Policy Gradient and Actor-Critic Learning in Continuous Time and Space: Theory and Algorithms](<https://arxiv.org/pdf/2111.11232v1#page=31>) · arXiv 2111.11232v1 · Section 6, Conclusion, p. 31.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-642) · [All questions](../../../README.md)

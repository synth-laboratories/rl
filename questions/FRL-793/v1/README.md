# What are the exact finite-width nonlinear effective-rank collapse dynamics in bootstrapped Q-learning, and what minimal regularizer guarantees both non-collapse and convergence to Q*?

FRL-793 · Revision 1 · Open question · Adapted from the formulation of 27 Oct 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-793.html)

Representation learning › Nonlinear effective-rank collapse in bootstrapped Q-learning · Finite-width ReLU Q-networks under off-policy max-backup control and high UTD · Effective-rank trajectory srank_δ(Φ_k) and minimal Q*-convergent regularizer

Bootstrapped value-based deep RL suffers severe penultimate-layer effective-rank collapse at high replay ratios, yet existing rank-collapse proofs treat only fixed-policy normal kernel operators or deep linear networks with an assumed explicit rank surrogate. Exact finite-width nonlinear ReLU dynamics under max-backup control and provable collapse-preventing regularizers converging to Q* remain open.

## Formulation

Let Φ_k in ℝ^{|D| × d} be the penultimate-layer feature matrix of a finite-width nonlinear (ReLU) Q-network Q_{θ_k}(s, a) = w_k^T φ_{θ_k}(s, a) after k iterations of bootstrapped fitted Q-iteration or DQN with control targets y_k(s, a) = r(s, a) + γ max_{a'} Q_{\bar{θ}_k}(s', a'), replay ratio (UTD) σ, and target update rate τ_targ. Define the δ-effective rank srank_δ(Φ) := min{r : ∑_{i=1}^r σ_i(Φ) / ∑_{j=1}^d σ_j(Φ) ≥ 1 − δ}. Existing theory covers only fixed-policy normal kernel operators (Theorem 4.1) or deep linear networks with an assumed penalty (Theorem 4.2).

$$
\mathbb{E}[\mathrm{srank}_{\delta}(\Phi_k)]=f(k,\sigma,\tau_{\mathrm{targ}},\gamma,m)\to r_{\infty}\ll d\ \Longleftrightarrow\ \exists\,\mathcal{R}(\theta):\liminf_{k\to\infty}\mathrm{srank}_{\delta}(\Phi_k)\ge r_{\mathrm{opt}}\ \wedge\ Q_{\theta_k}\to Q^*.
$$

Characterize the exact finite-width nonlinear (ReLU) SGD and gradient-flow dynamics of feature effective rank srank_δ(Φ_k) under off-policy control bootstrapping (Bellman optimality operator T*, non-normal P^{π_k}, moving target networks, and high UTD σ), and determine the minimal explicit regularizer or normalization that provably prevents rank collapse while guaranteeing convergence to Q*.

## What the evidence establishes

- **Kumar et al. · 25 Oct 2021** · [Theorems 4.1–4.2, pp. 5–7, and Section 5, Eq. 6, p. 8, p. 6](<https://arxiv.org/pdf/2010.14498v2#page=6>) — Identifies implicit under-parameterization in bootstrapped deep Q-learning, proves collapse in fixed-policy kernel and deep-linear surrogate models while noting the true nonlinear implicit penalty is unknown, and proposes a heuristic singular-value regularizer.
- **Sokar et al. · 13 Jun 2023** · [Sections 3–6, pp. 4–9, p. 6](<https://arxiv.org/pdf/2302.12902v2#page=6>) — Demonstrates that high replay ratios exacerbate dormant ReLU neurons alongside representation rank drop in deep RL and proposes heuristic neuron recycling without finite-width nonlinear rank-dynamics proofs.
- **Lyle et al. · 27 Nov 2023** · [Sections 3–5, pp. 4–8, p. 5](<https://arxiv.org/pdf/2303.01486v4#page=5>) — Shows that representation rank collapse interacts with activation saturation and optimization curvature in deep RL, leaving nonlinear control bootstrapping dynamics open.
- **Wille et al. · 16 Dec 2026** · [Sections 2–4, pp. 3–10, p. 4](<https://arxiv.org/pdf/2612.27450v1#page=4>) — Analyzes target-network refresh schedules for linear and tabular Q-learning stability without characterizing finite-width nonlinear feature-rank collapse.

Fixed-policy evaluation proofs with normal transition-kernel operators, deep-linear surrogate-penalty analyses where the actual implicit regularizer h is assumed rather than derived, or heuristic regularizers without non-asymptotic nonlinear convergence proofs to Q* do not resolve this problem.

## Source

Aviral Kumar, Rishabh Agarwal, Dibya Ghosh, Sergey Levine · [Implicit Under-Parameterization Inhibits Data-Efficient Deep Reinforcement Learning](<https://arxiv.org/pdf/2010.14498v2#page=7>) · ICLR 2021 · arXiv 2010.14498v2 · Section 4.2, Eq. 5 and Theorem 4.2, pp. 6–7, and Section 5, p. 8, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-793) · [All questions](../../../README.md)

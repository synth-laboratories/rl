# Does single-timescale Actor-Critic admit an explicit O(μ^(−1)/√t) discrete-time Lyapunov function, and can first-order single-loop PG achieve Õ(ε^(−2)) global sample complexity without uniform Fisher non-degeneracy?

FRL-823 · Revision 1 · Conjecture · Adapted from the formulation of 4 Mar 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-823.html)

Optimization › Single-timescale AC Lyapunov and non-FND global PG · Single-timescale linear-critic AC and single-loop first-order stochastic PG · Explicit O(μ^(−1)/√t) Lyapunov function and Õ(ε^(−2)) global complexity without FND

Olshevsky and Gharesifard establish O(μ^(−2) ε^(−2)) stationarity for single-timescale actor-critic via a windowed small-gain argument and conjecture that an explicit pointwise Lyapunov function attains the same O(μ^(−1)/√t) rate. In parallel, Õ(ε^(−2)) global sample complexity for single-loop stochastic PG still requires both Hessian-vector products and uniform Fisher non-degeneracy that fails on softmax and neural policies.

## Formulation

Consider single-timescale Actor-Critic with linear critic Q_ω(s,a) = φ(s,a)^T ω and smooth actor π_θ performing one critic TD step and one actor PG step at proportional step sizes α_t ≍ β_t ≍ t^(−1/2) under critic exploration condition sup_θ λ_max((A_θ + A_θ^T)/2) ≤ −μ/2 strictly negative and approximation error δ. Separately, consider single-loop stochastic PG/AC aiming for ε-global optimality on smooth policies whose Fisher information matrix F(θ) can become singular (λ_min(F(θ)) → 0) near deterministic optima.

$$
\mathbb{E}[\mathcal{V}_{t+1}-\mathcal{V}_t]\le -c_1\beta_t\bigl(\|\nabla J(\theta_t)\|^2+\mu\|\omega_t-\omega_{\theta_t}\|^2\bigr)+c_2\beta_t^2+c_3\beta_t\delta^2,\quad \widetilde{O}(\varepsilon^{-2})\ \text{without FND}.
$$

First (Olshevsky–Gharesifard Conjecture), does there exist an explicit discrete-time Lyapunov function V_t(θ_t, ω_t) for single-timescale actor-critic certifying anytime O(μ^(−1)/√t + δ) convergence without tail-windowed small-gain bounds or artificial critic buffers? Second, can a purely first-order single-loop stochastic PG or AC algorithm achieve Õ(ε^(−2)) global sample complexity without Hessian-vector products and without uniform Fisher non-degeneracy F(θ) ⪰ μ_F I?

## What the evidence establishes

- **Agarwal et al. · Feb 2021** · [Section 4–5, pp. 14–22, p. 14](<https://jmlr.org/papers/volume22/19-736/19-736.pdf#page=14>) — Establishes global optimality benchmarks for policy gradient methods and highlights how Fisher matrices of softmax and neural policies degenerate near deterministic optimal policies.
- **Olshevsky & Gharesifard · 25 May 2023** · [Theorem 4.1, p. 8, and Remark 5.18, p. 25, p. 25](<https://arxiv.org/pdf/2203.02591v4#page=25>) — Proves O(μ^(−2) ε^(−2)) sample complexity for single-timescale linear-critic AC via a nonlinear small-gain theorem over tail windows [T/2, T − 1] and explicitly conjectures an explicit Lyapunov function.
- **Fatkhullin et al. · 8 Nov 2023** · [Theorems 1–2, Section 5–6, p. 8, and Appendix B, p. 18, p. 8](<https://arxiv.org/pdf/2302.01734v2#page=8>) — Achieves Õ(ε^(−2.5)) first-order (N-PG-IGT) and Õ(ε^(−2)) Hessian-aided (N-HARPG) global sample complexity under uniform Fisher non-degeneracy, explicitly leaving relaxation of uniform FND and bounded score/Hessian regularity open.

Two-timescale O(ε^(−2.5)) actor-critic bounds, tail-averaged small-gain proofs without an explicit Lyapunov decay functional, or global Õ(ε^(−2)) PG bounds relying on uniform Fisher non-degeneracy F(θ) ⪰ μ_F I and Hessian-vector products do not settle either part of this question.

## Source

Alex Olshevsky, Bahman Gharesifard · [A Small-Gain Analysis of Single Timescale Actor Critic](<https://arxiv.org/pdf/2203.02591v4#page=25>) · SIAM J. Control Optim. 2023 · arXiv 2203.02591v4 · Theorem 4.1, p. 8, and Remark 5.18, p. 25.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-823) · [All questions](../../../README.md)

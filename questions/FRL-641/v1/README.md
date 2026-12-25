# Can a tractable adaptive LQG controller close the T^(2/3) to square-root regret gap without closed-loop persistence of excitation?

FRL-641 · Revision 1 · Open question · Adapted from the formulation of 31 Jan 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-641.html)

Partial observability › Adaptive LQG control · Unknown stochastic partial observation · System-theoretic minimax regret

For fully observed stochastic LQR, Õ(√T) regret is settled, whereas unknown partially observed LQG control attains Õ(T^(2/3)) generally and Õ(√T) only under restrictive stability or persistence-of-excitation assumptions. Can a tractable controller match Ziemann–Sandberg's Fisher-information lower bound across general stabilizable, detectable LQG systems?

## Formulation

Consider a discrete-time stochastic LQG system x_{t+1} = A x_t + B u_t + w_t, y_t = C x_t + v_t with unobserved state x_t in R^(d_x), Gaussian process and observation noise covariances (W, V), unknown stabilizable and detectable matrices (A, B, C), and quadratic stage cost c_t = y_t^T Q y_t + u_t^T R u_t with Q, R positive definite. Regret Reg_T = ∑_{t=1}^T (c_t − J^*) is measured against the optimal steady-state Kalman-filter LQG controller K^* without assuming open-loop stability, a known stabilizing controller, or closed-loop persistence of excitation.

$$
\mathrm{Reg}_T := \sum_{t=1}^{T}(c_t - J^*) \le \widetilde{O}\bigl(\operatorname{poly}(d_x, d_u, d_y)\sqrt{T}\bigr)\quad \text{vs.}\quad \Omega\bigl(T^{1 - 1/\rho^*}\bigr).
$$

Whenever the local Fisher-information matrix along the optimal LQG controller is non-singular, does there exist a computationally efficient algorithm achieving Õ(poly(d) √T) regret matching the system-theoretic Cramér–Rao lower bound without extra stability or persistence assumptions—and when Fisher singularities occur, what is the exact minimax regret rate over open-loop identifiable LQG classes?

## What the evidence establishes

- **Lale et al. · 31 Jan 2020** · [Section 3–4 and Section 6, p. 12, p. 12](<https://arxiv.org/pdf/2002.00082v1#page=12>) — Proves ExpCommit achieves Õ(T^(2/3)) regret for general unknown LQG systems via Markov-parameter identification, noting √T requires stronger closed-loop excitation.
- **Ziemann & Sandberg · 5 Jan 2022** · [Sections IV–VI and Conclusion, p. 18, p. 18](<https://arxiv.org/pdf/2201.01680v1#page=18>) — Establishes local minimax Cramér–Rao and Fisher-information regret lower bounds for adaptive LQG, leaving matching tractable upper bounds in system-theoretic quantities open.
- **Liu · 1 Nov 2026** · [Theorems 1–2, p. 5, and Section 8, p. 14, p. 5](<https://arxiv.org/pdf/2611.01739v1#page=5>) — Classifies expected minimax regret on compact affine LQG parameter families as bounded, logarithmic, linear, or Θ(T^(1−1/ρ^*)) depending on Fisher-information degeneracy.

Fully observed LQR (C = I, V = 0) and adversarial nonstochastic disturbances with general convex losses are distinct settings. Algorithms requiring a known stabilizing controller or open-loop stability fall outside the general setting.

## Source

Sahin Lale, Kamyar Azizzadenesheli, Babak Hassibi, Anima Anandkumar · [Regret Minimization in Partially Observable Linear Quadratic Control](<https://arxiv.org/pdf/2002.00082v1#page=12>) · arXiv 2002.00082v1 · Section 6, Conclusion and Future Work, p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-641) · [All questions](../../../README.md)

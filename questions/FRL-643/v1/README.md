# Can a polynomial-time online controller achieve square-root regret on unknown bilinear or adversarially switched linear dynamical systems?

FRL-643 · Revision 1 · Open question · Adapted from the formulation of 22 Jun 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-643.html)

Optimization › Nonlinear adaptive control · Bilinear and switched systems · Polynomial-time √T regret

The LC3 algorithm achieves statistically optimal square-root regret for unknown linearly parameterized nonlinear dynamical systems, but relies on an intractable optimistic nonlinear planning oracle. Can a polynomial-time online algorithm achieve Õ(√T) regret for unknown bilinear systems or adversarially switched linear systems?

## Formulation

Consider two non-LTI discrete-time continuous control models over horizon T with isotropic Gaussian process noise ε_t: (a) an unknown bilinear system x_{t+1} = A x_t + B u_t + ∑_{j=1}^{d_u} u_{t,j} N_j x_t + ε_t under mean-square stabilizability and smooth quadratic cost c(x, u); and (b) an adversarially switched linear system x_{t+1} = A_{σ_t} x_t + B_{σ_t} u_t + ε_t with M unknown modes and unobserved mode sequence σ_t undergoing at most S_T switches.

$$
\mathrm{Reg}_T \le \widetilde{O}\bigl(\operatorname{poly}(d_x, d_u, M)\sqrt{S_T T}\bigr),\qquad T_{\mathrm{compute}} \le \operatorname{poly}(d_x, d_u, M, T).
$$

For unknown mean-square stabilizable bilinear systems (with S_T = 1) or adversarially switched linear systems with M unknown modes and S_T switches, does there exist a polynomial-time online control algorithm achieving the displayed square-root regret bound without an intractable global nonconvex planning oracle, or do bilinear matrix inequalities impose a computational-statistical barrier?

## What the evidence establishes

- **Kakade et al. · 22 Jun 2020** · [Section 3, pp. 5–8, p. 6](<https://arxiv.org/pdf/2006.12466v1#page=6>) — Proves Õ(√T) statistical regret for unknown nonlinear control via LC3 while leaving polynomial-time approximation of its optimistic planning oracle to future work.
- **Sattar et al. · 29 Aug 2022** · [Theorems 1 and 2, p. 3, p. 3](<https://arxiv.org/pdf/2208.13915v1#page=3>) — Establishes finite-sample single-trajectory system identification for marginally mean-square stable bilinear dynamical systems without online adaptive control regret bounds.
- **Zheng & Ye · 3 Jul 2024** · [Theorems 3–6, pp. 8–10, and Section 6, p. 13, p. 13](<https://arxiv.org/pdf/2407.02743v1#page=13>) — Develops two-stage identification for switched linear systems under constrained switching, leaving tractable online adaptive control under adversarial unobserved switches open.

Single-mode LTI LQR is already settled in polynomial time. Statistically optimal algorithms that assume an unimplemented optimistic nonlinear optimal-control oracle (such as LC3) or restrict switching to observed stochastic Markov modes do not resolve the question.

## Source

Sham Kakade, Akshay Krishnamurthy, Kendall Lowrey, Motoya Ohnishi, Wen Sun · [Information Theoretic Regret Bounds for Online Nonlinear Control](<https://arxiv.org/pdf/2006.12466v1#page=6>) · arXiv 2006.12466v1 · Section 3, pp. 5–8, p. 6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-643) · [All questions](../../../README.md)

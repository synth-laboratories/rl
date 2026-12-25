# What is the exact computational complexity of static CVaR and EVaR MDPs beyond augmented dynamic programming, and can polynomial-time online linear-MDP RL achieve √(K/τ) static-CVaR regret?

FRL-715 · Revision 1 · Open question · Adapted from the formulation of 24 Apr 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-715.html)

Planning › Risk-sensitive Markov decision processes · Static CVaR and EVaR objectives in tabular and linear MDPs · Planning complexity and online static-CVaR regret

Standard risk-level augmented dynamic programming decompositions were proved inherently suboptimal for static CVaR and EVaR MDPs regardless of discretization resolution. The exact planning complexity for history-dependent and stationary Markovian policies—and polynomial-time √(K/τ) online static-CVaR RL in linear MDPs—remains open.

## Formulation

Let M = (S, A, P, r, γ, s_0) be a finite episodic (horizon H) or γ-discounted MDP with random return Z(π) under policy π in the history-dependent class Π_HD or stationary Markovian class Π_SM. For risk level τ in (0, 1), static Conditional Value-at-Risk is CVaR_τ(Z) = sup_q {q − τ^(−1) E[(q − Z)_+]} and static Entropic Value-at-Risk is EVaR_τ(Z) = sup_{β positive} {−β^(−1) log E[exp(−β Z)] + β^(−1) log τ}. In online episodic linear MDPs of dimension d over K episodes, the learner seeks minimal static-CVaR regret.

$$
\mathrm{CVaR}_{\tau}(Z(\pi))=\sup_{q\in\mathbb{R}}\Bigl\{q-\frac{1}{\tau}\mathbb{E}\bigl[(q-Z(\pi))_{+}\bigr]\Bigr\},\qquad R_K^{\mathrm{lin}}=\widetilde{O}\!\Bigl(\mathrm{poly}(d,H)\sqrt{K/\tau}\Bigr).
$$

For finite-horizon and discounted MDPs with rational data, what is the exact complexity (FPTAS/P versus strongly NP-hard or PSPACE-hard) of computing an ε-optimal policy in Π_HD and an optimal stationary Markovian policy in Π_SM for static CVaR_τ and EVaR_τ? In d-dimensional episodic linear MDPs, can a polynomial-time online algorithm achieve Õ(poly(d, H) √(K/τ)) static-CVaR regret without intractable global distribution-estimation oracles?

## What the evidence establishes

- **Chow et al. · 6 Jun 2015** · [Section 3, Theorem 2, p. 6, and Section 4, Theorems 4–5, p. 7, p. 7](<https://arxiv.org/pdf/1506.02188v1#page=7>) — Proposes the risk-level augmented dynamic programming formulation for static CVaR MDPs and establishes the robustness duality interpretation of CVaR.
- **Du et al. · 6 Jun 2022** · [Section 4, Theorems 1–2, pp. 6–7, and Section 7, p. 10, p. 6](<https://arxiv.org/pdf/2206.02678v1#page=6>) — Derives near-optimal regret and sample complexity for tractable iterated CVaR and worst-path RL, contrasting dynamic risk measures against non-Markovian static CVaR.
- **Hau et al. · 24 Apr 2023** · [Section 3, Theorem 3.2, p. 4, Section 4, Theorem 4.1, p. 7, and Section 6, p. 11, p. 4](<https://arxiv.org/pdf/2304.12477v1#page=4>) — Proves that risk-level augmented dynamic programming decompositions for static CVaR and EVaR are inherently inexact due to minimax interchange failure, while showing VaR admits an exact decomposition.
- **Zhao et al. · 20 Nov 2023** · [Section 4.3, Theorem 4.1, p. 8, and Sections 5–6, pp. 9–12, p. 9](<https://arxiv.org/pdf/2311.11965v1#page=9>) — Gives sample-efficient static-CVaR RL in low-rank MDPs with suboptimal τ and H^7 scaling using computationally intractable MLE/planning oracles, leaving sharp polynomial-time linear-MDP rates open.

Iterated or dynamic risk objectives that restore Bellman recursions, Value-at-Risk (VaR) decompositions, or tabular online algorithms that bypass function approximation do not resolve static CVaR/EVaR planning or linear-MDP learning.

## Source

Jia Lin Hau, Erick Delage, Mohammad Ghavamzadeh, Marek Petrik · [On Dynamic Program Decompositions of Static Risk Measures](<https://arxiv.org/pdf/2304.12477v1#page=4>) · arXiv 2304.12477v1 · Section 3, Theorem 3.2, p. 4, Section 4, Theorem 4.1, p. 7, and Section 6, p. 11.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-715) · [All questions](../../../README.md)

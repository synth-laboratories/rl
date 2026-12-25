# What is the exact asymptotic optimal expected rank in Robbins' full-information stopping problem?

FRL-665 · Revision 1 · Open question · Adapted from the formulation of 27 Aug 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-665.html)

Planning › Optimal stopping · Full-information minimum rank · Asymptotic expected rank

Robbins' minimum-rank stopping problem turns sequential selection into a fully history-dependent infinite-state Markov decision process. Planar Poisson embeddings and sliding-window bounds narrow the limiting optimal expected rank V inside (2.2202, 2.313633), yet its exact value and optimal stopping structure remain unknown.

## Formulation

Let X_1, …, X_n be i.i.d. Uniform[0, 1] scores observed sequentially with full information of past values. At each step k in {1, …, n}, a non-anticipating stopping rule τ adapted to σ(X_1, …, X_k) must either stop irrevocably on X_k or reject it forever, with τ ≤ n. Define the true overall rank R_k = 1 + ∑_{j=1}^n 1{X_j ≤ X_k, j ≠ k}, the finite-horizon optimum v_n = inf_τ E[R_τ], and the limiting value V = lim_{n→∞} v_n (equivalently realized by optimal stopping on a unit-rate planar Poisson process on [0, 1] × [0, ∞)).

$$
v_n := \inf_{\tau \in \mathcal{T}_n}\mathbb{E}\bigl[R_n(\tau)\bigr],\qquad V := \lim_{n\to\infty} v_n \in (2.2202,\; 2.313633).
$$

Determine the exact asymptotic value V = lim_{n→∞} v_n of Robbins' full-information minimum-rank optimal stopping problem (or certify V with matching rigorous upper and lower bounds to arbitrary precision), and characterize the optimal stopping policy in the planar Poisson limit—including whether any finite-dimensional sufficient statistic captures full history dependence.

## What the evidence establishes

- **Brice et al. · 27 Aug 2026** · [Section 1, p. 2, and Theorems 1–2, p. 13, p. 2](<https://arxiv.org/pdf/2608.27419v1#page=2>) — Formulates Robbins' problem via finite-state MDP abstractions with limit-convergent upper bounds computed up to n = 100 and notes both the optimal strategy and exact limit V remain open.
- **Goldenshluger & Malinovsky · 24 Oct 2026** · [Theorem 2, p. 12, and Section 5, p. 18, p. 12](<https://arxiv.org/pdf/2610.33701v1#page=12>) — Derives exact finite-n dynamic programming characterizations for full-information rank-dependent stopping including Robbins' problem, highlighting the rapid growth of history state space.
- **Gnedin & Carreira · 12 Dec 2026** · [Abstract, p. 1, Section 8.7, p. 44, and Section 9, Open problems, p. 44, p. 1](<https://arxiv.org/pdf/2612.20230v1#page=1>) — Embeds Robbins' problem in the planar Poisson process, computes exact memoryless limit W = 2.32659, establishes sliding-window upper bound below 2.313633 and guard lower bounds above 2.2202 (2.27 numerically), and lists exact V and convergence order of V − v_n as open.

Memoryless threshold rules (whose exact limit is W ≈ 2.32659) and finite-window or finite-memory MDP abstractions provide only upper bounds, while prophet or partial-memory relaxations provide only lower bounds unless their gap vanishes.

## Source

Léonard Brice, F. Thomas Bruss, Anirban Majumdar, Jean-François Raskin · [Algorithms for Robbins' Problem using Markov Decision Processes](<https://arxiv.org/pdf/2608.27419v1#page=2>) · arXiv 2608.27419v1 · Section 1, p. 2, and Section 7, Possible Future Works, p. 22.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-665) · [All questions](../../../README.md)

# What is the exact minimax regret scaling in low-rank matrix bandits and higher-order low-rank tensor bandits?

FRL-689 · Revision 1 · Open question · Adapted from the formulation of 4 Jun 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-689.html)

Exploration › Structured bandits · Low-rank matrix and tensor arms · Minimax regret and tensor gap

Rank-r d_1 × d_2 matrix bandits have Θ((d_1 + d_2)r) parameters, yet known polynomial-time algorithms incur Õ((d_1 + d_2)^{3/2} √(rT)) regret against Ω((d_1 + d_2)√(rT)) lower bounds. Closing this √(d_1 + d_2) dimension gap—and settling minimax lower bounds and computational-statistical gaps for order-N ≥ 3 tensor bandits—remains open.

## Formulation

In stochastic low-rank matrix bandits, an unknown parameter matrix Θ^* in R^{d_1 × d_2} has rank r ≪ min(d_1, d_2) and bounded norm ‖Θ^*‖_F ≤ 1. At each round t = 1, …, T, the learner selects an arm X_t in a bounded matrix set X (or rank-1 bilinear arm x_t y_t^T) and observes y_t = ⟨Θ^*, X_t⟩ + η_t with 1-sub-Gaussian noise. In order-N ≥ 3 low-rank tensor bandits, Θ^* is generalized to a tensor T^* in R^{d_1 × … × d_N} of Tucker multilinear rank (r_1, …, r_N) with effective dimension d_eff = ∏_j r_j + ∑_j d_j r_j.

$$
\Omega\bigl((d_1+d_2)\sqrt{rT}\bigr)\ \le\ R^*(d_1,d_2,r,T)\ \le\ \widetilde{O}\bigl((d_1+d_2)^{3/2}\sqrt{rT}\bigr),\qquad y_t=\langle\Theta^*,X_t\rangle+\eta_t.
$$

First, determine the exact minimax regret R^*(d_1, d_2, r, T) for low-rank matrix bandits without 1/σ_r(Θ^*) singular-value penalties, resolving whether the extra √(d_1 + d_2) factor in Õ((d_1 + d_2)^{3/2}√(rT)) is fundamental or removable. Second, establish matching information-theoretic minimax lower and upper bounds for order-N ≥ 3 Tucker-rank tensor bandits, and determine whether polynomial-time algorithms suffer a strict Tensor-PCA-like computational-statistical gap.

## What the evidence establishes

- **Lu et al. · 4 Jun 2020** · [Section 4, Theorem 1, p. 4, Section 7, p. 8, and Section 9, p. 9, p. 8](<https://arxiv.org/pdf/2006.02948v1#page=8>) — Proves Õ((d_1 + d_2)^{3/2}√(rT)) regret for low-rank generalized linear bandits via LowLOC/LowGLOC while noting the √(d_1 + d_2) gap against known lower bounds.
- **Hao et al. · 31 Jul 2020** · [Section 4, Theorems 4.3 and 4.5, p. 7, and Section 6, Conclusion, p. 9, p. 9](<https://arxiv.org/pdf/2007.15788v1#page=9>) — Introduces stochastic low-rank tensor bandits with Tucker-rank upper bounds via epoch-greedy and explore-then-commit algorithms without matching multilinear lower bounds or adaptive UCB guarantees.
- **Jang et al. · 17 Feb 2024** · [Section 3, Theorem 3.2, p. 5, and Section 4, Theorem 4.1 and Open Question, pp. 7–8, p. 8](<https://arxiv.org/pdf/2402.11156v1#page=8>) — Improves arm-set-dependent low-rank matrix bandit estimation via LowPopArt while highlighting geometry-dependent and general minimax regret lower bounds as open.
- **Kang et al. · 26 Apr 2024** · [Section 4, Theorem 4.1, p. 5, and Section 5, Theorem 5.1, p. 10, p. 10](<https://arxiv.org/pdf/2404.17709v1#page=10>) — Extends low-rank matrix bandits to heavy-tailed rewards with finite (1 + δ) moments while inheriting the persistent dimension-rank gap.

Bounds that scale inversely with the smallest nonzero singular value σ_r(Θ^*), specialized finite-arm or known-covariance guarantees, and upper bounds without matching lower bounds do not settle the minimax dimension-rank threshold.

## Source

Yangyi Lu, Amirhossein Meisami, Ambuj Tewari · [Low-Rank Generalized Linear Bandit Problems](<https://arxiv.org/pdf/2006.02948v1#page=8>) · arXiv 2006.02948v1 · Section 7, Lower Bound, p. 8, and Section 9, Conclusion & Future Work, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-689) · [All questions](../../../README.md)

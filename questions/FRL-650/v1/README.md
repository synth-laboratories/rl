# Does adaptivity strictly improve the competitive ratio of single-item prophet secretary beyond 0.7223, and can general matching prophet secretary beat 1 − 1/e?

FRL-650 · Revision 1 · Open question · Adapted from the formulation of 17 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-650.html)

Planning › Optimal stopping · Random-order prophet secretary · Adaptive competitive ratio

A December 2026 result pinned the optimal non-adaptive prophet secretary competitive ratio inside (0.7221, 0.7223), while the best general upper bound stands at 0.7235 and general-graph matching prophet secretary remains at 1 − 1/e. Does adaptivity strictly help, and what is the exact adaptive constant?

## Formulation

In the single-item prophet secretary problem, n independent nonnegative random variables X_1, …, X_n with known distributions D_1, …, D_n arrive at independent uniformly random times t_i in [0, 1]. Upon observing (i, t_i, X_i), an online stopping rule τ irrevocably accepts or rejects X_i, accepting at most one item. A non-adaptive rule uses thresholds θ_i(t) independent of past arrivals, while an adaptive rule may condition on the entire observed history. Write α_NA^* and α_AD^* for the optimal worst-case non-adaptive and adaptive competitive ratios inf E[X_τ] / E[max_i X_i].

$$
0.7221 < \alpha_{\mathrm{NA}}^* < 0.7223 \le \alpha_{\mathrm{AD}}^* \le 0.7235,\qquad \alpha_{\mathrm{match}}^* > 1 - e^{-1}\ \text{for general graphs}.
$$

Determine whether adaptivity strictly improves the single-item prophet secretary competitive ratio (α_AD^* strictly greater than α_NA^*), determine the exact value of α_AD^* inside [0.7221, 0.7235], and determine whether general-graph edge-arrival prophet secretary matching beats 1 − 1/e by a positive constant.

## What the evidence establishes

- **Esfandiari et al. · 5 Jul 2015** · [Section 1, pp. 1–4, p. 4](<https://arxiv.org/pdf/1507.01155v1#page=4>) — Introduces the prophet secretary problem and establishes the 1 − 1/e competitive ratio via time-varying thresholds.
- **Correa et al. · 19 Jul 2018** · [Theorems 3 and 5, pp. 7–8, and Section 4.1, p. 10, p. 7](<https://arxiv.org/pdf/1807.07483v1#page=7>) — Breaks 1 − 1/e to 0.669 using blind strategies and proves an upper bound of 0.675 for blind algorithms.
- **Giambartolomei et al. · 8 Apr 2023** · [Section 1, pp. 5 and 7, p. 5](<https://arxiv.org/pdf/2304.04024v1#page=5>) — Separates random-order prophet secretary from order selection by proving the tightest general adaptive upper bound α_AD^* ≤ 0.7235.
- **Chen et al. · 2 Nov 2024** · [Section 1, pp. 2 and 4, p. 2](<https://arxiv.org/pdf/2411.01191v1#page=2>) — Reaches 0.688 for single-item prophet secretary and 0.641 for bipartite vertex-arrival matching while noting general matching prophet secretary remains open.
- **Jiang et al. · 17 Dec 2026** · [Theorem 1.1, p. 3, p. 3](<https://arxiv.org/pdf/2612.29565v1#page=3>) — Pinpoints the optimal non-adaptive prophet secretary competitive ratio inside (0.7221, 0.7223), narrowing the adaptive gap to [0.7221, 0.7235].

Free-order (order-selection) prophet inequalities and i.i.d. prophet inequalities (whose optimal constant is Γ^* ≈ 0.7454) are already settled and distinct from uniformly random arrival order.

## Source

Tianle Jiang, Haolong Li, Zhihao Gavin Tang, Xiaowei Wu · [Optimal Non-Adaptive Algorithm for Prophet Secretary](<https://arxiv.org/pdf/2612.29565v1#page=3>) · arXiv 2612.29565v1 · Section 1, Theorem 1.1, pp. 2–4, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-650) · [All questions](../../../README.md)

# Must one-input LQR incur quadratic early regret in the state dimension?

FRL-404 · Revision 1 · Open question · Posed 27 Jan 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-404.html)

Exploration › Adaptive linear control · One control input · Expected regret

The leading asymptotic regret rate of adaptive linear quadratic control is known up to logarithmic factors. Simchowitz and Foster ask whether the additional term quadratic in the state-plus-input dimension is unavoidable.

## Formulation

Observe a fully observed trajectory x(t+1)=Ax(t)+Bu(t)+w(t) from x(0)=0, with d state coordinates, scalar control u(t), and independent N(0,I_d) noise. Both matrices are unknown, ||B||≤1, and A is (γ,κ)-strongly stable: for an invertible S, ||S||·||S⁻¹||≤κ and ||SAS⁻¹||≤1−γ, all in operator norm, for fixed γ in (0,1) and κ≥1. Zero feedback is a supplied stabilizer. A causal learner can randomize and chooses each control after observing x(t). Its known cost is ||x(t)||²+u(t)². Let R_T be the cumulative cost minus T times the optimal infinite-horizon average cost of the true system. Let M_d be this class at fixed γ,κ. The learner knows the bounds and T=d².

$$
\inf_{\pi}\sup_{(A,B)\in\mathcal M_d}\mathbb E[R_{d^2}(\pi)]\ge \frac{c d^2}{(\log d)^q}
$$

Do dimension-independent constants γ in (0,1), κ≥1, c strictly positive and q≥0 exist such that the inequality holds for all sufficiently large d? The authors ask if their additive quadratic dimension term is unavoidable. Choosing one control input and horizon d² gives a specific test of that term in their strongly stable model. At this horizon their leading square-root time expression grows as d^(3/2). The source gives a high-probability upper bound, while the displayed lower bound uses expected regret. Other horizons remain separate.

## What the evidence establishes

- **Simchowitz & Foster · Jul 2020** · [Corollary 1, p. 7](<https://proceedings.mlr.press/v119/simchowitz20a/simchowitz20a.pdf#page=7>) — For strongly stable nominal instances with nonzero smallest singular value of A, the local expected-regret lower bound scales as the square root of input dimension squared times state dimension times horizon, up to stability and singular-value factors.
- **Simchowitz & Foster · Jul 2020** · [Corollary 2, p. 7](<https://proceedings.mlr.press/v119/simchowitz20a/simchowitz20a.pdf#page=7>) — The strongly stable high-probability upper bound has the same leading expression up to logarithms and stability factors, plus an additive term quadratic in state-plus-input dimension.
- **Jedra & Proutiere · Mar 2022** · [Theorem 1 and following doubling-schedule bound, p. 5](<https://proceedings.mlr.press/v151/jedra22a/jedra22a.pdf#page=5>) — A later certainty-equivalent learner gives expected-regret upper bounds. Its refinement for geometrically spaced policy-update times still has a quadratic state-dimension term multiplied by further factors and log(T).
- **Bartos et al. · 21 Aug 2026** · [Theorem IV.1, p. 5](<https://arxiv.org/pdf/2603.28938v2#page=5>) — An intrinsic-reward exploration method obtains the square-root time rate up to logs with high probability under its initialization and system assumptions. Its bound leaves early dimension dependence unresolved.

The benchmark uses one scalar action, fixed strongly stable unknown dynamics and the infinite-horizon average-cost comparator.

## Source

Max Simchowitz, Dylan J. Foster · [Naive Exploration is Optimal for Online LQR](<https://proceedings.mlr.press/v119/simchowitz20a/simchowitz20a.pdf#page=7>) · ICML 2020 · Section 2.3, paragraph after Corollary 2, p. 7.

[Original formulation · 2020 preprint, p. 8](<https://arxiv.org/pdf/2001.09576v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-404) · [All questions](../../../README.md)

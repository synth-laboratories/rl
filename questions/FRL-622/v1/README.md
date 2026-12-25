# Can a black-box reduction from offline nonconvex stochastic optimization to online convex optimization inherit adaptive regret?

FRL-622 · Revision 1 · Open question · Adapted from the formulation of Jun 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-622.html)

Optimization › Nonconvex optimization · Black-box OCO reduction · Expected gradient norm

Adaptive optimizers such as AdaGrad and Adam are derived from online convex optimization, yet no general black-box conversion converts adaptive regret guarantees into strictly faster smooth nonconvex convergence. Can a black-box reduction achieve the conjectured regret-to-gradient-norm bound?

## Formulation

Let f on R^d be a differentiable, possibly nonconvex function bounded below with initial suboptimality f(x_1) − f^* ≤ M and β-Lipschitz gradient. A stochastic first-order oracle returns unbiased noisy gradients g(x; ξ) with bounded variance σ². Suppose A is an arbitrary black-box online convex optimization algorithm over a convex decision set K ⊂ R^d guaranteeing worst-case linear-loss regret Regret_T(A) over T rounds. A black-box reduction queries the stochastic gradient oracle T times while invoking A solely through its input-output interface and outputs iterates x_1, …, x_T.

$$
\frac{1}{T}\sum_{t=1}^{T}\mathbb{E}\bigl[\|\nabla f(x_t)\|_2\bigr] \le O\!\left(\frac{\sqrt{M\beta}\cdot\mathrm{Regret}_T(\mathcal{A})}{T}\right).
$$

Does there exist a black-box reduction from smooth stochastic nonconvex optimization to any online convex optimization algorithm A that guarantees the displayed expected average gradient-norm bound (inheriting AdaGrad-type coordinate or matrix-adaptive dimension speedups while matching O(T^(−1/4)) under noise and O(T^(−1/2)) without noise), or is such a black-box reduction impossible?

## What the evidence establishes

- **Cutkosky et al. · Jul 2023** · [Section 2 and Discussion, p. 6, p. 6](<https://proceedings.mlr.press/v202/cutkosky23a/cutkosky23a.pdf#page=6>) — Establishes an online-to-nonconvex conversion achieving optimal O(ε^(−3) δ^(−1)) queries for nonsmooth Goldstein stationarity, while leaving improved deterministic smooth rates and adaptive regret transfer open.
- **Chen & Hazan · Jun 2024** · [Section 2, eq. (1), pp. 2–3, p. 2](<https://proceedings.mlr.press/v247/chen24e/chen24e.pdf#page=2>) — Formulates the black-box OCO-to-nonconvex reduction problem and shows that plugging AdaGrad's regret bound into eq. (1) would yield up to a √d speedup in favorable geometries.

The reduction may use only the black-box interface and regret guarantee of A without inspecting or modifying its internal step sizes. Conversions that recover only worst-case l_2 SGD rates or nonsmooth Goldstein stationarity without transferring adaptive regret speedups do not resolve the problem.

## Source

Xinyi Chen, Elad Hazan · [Open Problem: Black-Box Reductions & Adaptive Gradient Methods for Nonconvex Optimization](<https://proceedings.mlr.press/v247/chen24e/chen24e.pdf#page=2>) · COLT 2024 · PMLR 247 · Section 2, Problem statement, eq. (1), pp. 2–3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-622) · [All questions](../../../README.md)

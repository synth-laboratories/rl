# What are the necessary and sufficient weak-continuity conditions for the average-cost optimality equation in unbounded-cost Borel-space MDPs?

FRL-661 · Revision 1 · Open question · Adapted from the formulation of 2 Dec 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-661.html)

Markov chains › Infinite-horizon dynamic programming · Weakly continuous Borel MDPs · Existence of exact ACOE solutions

For Borel-space MDPs with unbounded inf-compact costs and weakly continuous transitions, the vanishing-discount method establishes the average-cost optimality inequality (ACOI) under mild relative-value boundedness, whereas upgrading ACOI to the exact average-cost optimality equation (ACOE) still requires strong equicontinuity or setwise-continuity hypotheses. What minimal conditions suffice?

## Formulation

Let (X, A, {A(x)}, q, c) be a discrete-time MDP on standard Borel spaces X and A with possibly noncompact action sets A(x), unbounded K-inf-compact nonnegative cost c(x, a), and weakly continuous transition kernel q(· | x, a). Let v_α(x) be the optimal α-discounted total cost, u_α(x) = v_α(x) − inf_y v_α(y) be the relative discounted value function, and w^* be the finite optimal long-run average cost.

$$
w^* + h(x) = \inf_{a\in A(x)}\!\left\{c(x, a) + \int_{\mathbb{X}} h(y)\, q(dy \mid x, a)\right\}\qquad \forall x \in \mathbb{X}.
$$

Without assuming uniform equicontinuity of {u_α}, geometric ergodicity, or setwise transition continuity, identify necessary and sufficient weak-continuity and growth conditions guaranteeing that the exact average-cost optimality equation (ACOE) admits a finite lower-semicontinuous solution (w^*, h) and that relative value iteration converges—or construct a weakly continuous counterexample satisfying ACOI while violating ACOE.

## What the evidence establishes

- **Feinberg et al. · 19 Feb 2012** · [Theorems 5.2 and 5.6, pp. 15–18, p. 15](<https://arxiv.org/pdf/1202.4122v1#page=15>) — Establishes the average-cost optimality inequality (ACOI) and existence of stationary optimal policies under weak continuity and K-inf-compactness.
- **Feinberg & Liang · 27 Sept 2016** · [Theorem 3.2, p. 5, and Theorem 4.5, p. 9, p. 5](<https://arxiv.org/pdf/1609.08252v1#page=5>) — Derives sufficient equicontinuity conditions for the exact ACOE under weak continuity and verifies them for inventory control.
- **Feinberg et al. · 2 Dec 2024** · [Theorems 3.1–3.8, pp. 5–10, p. 6](<https://arxiv.org/pdf/2412.01594v1#page=6>) — Sharpens subsequence boundedness conditions for ACOI and ACOE in infinite-state weakly continuous MDPs, while exact ACOE still requires stronger regularity than ACOI.

Finite-state MDPs and setwise-continuous or geometrically ergodic models are already settled. The gap isolates upgrading Fatou's inequality (ACOI) to exact equality (ACOE) under weak continuity alone.

## Source

Eugene A. Feinberg, Pavlo O. Kasyanov, Liliia S. Paliichuk · [Average-Cost MDPs with Infinite State and Action Sets: New Sufficient Conditions for Optimality Inequalities and Equations](<https://arxiv.org/pdf/2412.01594v1#page=6>) · arXiv 2412.01594v1 · Section 3, Theorems 3.1–3.8, pp. 4–10, p. 6.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-661) · [All questions](../../../README.md)

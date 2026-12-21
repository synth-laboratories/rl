# Can reusing the same trajectories save a horizon factor in policy evaluation?

FRL-081 · Revision 1 · Open question · Posed 17 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-081.html)

Learning theory › Off-policy evaluation · Unknown Markov logger · Complete trajectories

An evaluator estimates how a known target policy would perform using data from one unknown behavior policy. The current bound uses a separate group of trajectories for each stage. Can the evaluator save a factor of H in the trajectory count?

## Formulation

Use a finite layered H-stage MDP with a known fixed start and finite actions. At each stage the reward in [0,1] and successor have a product law given the history through the current pair. Observe independent complete trajectories from one unknown fixed Markov logger b. The target policy e is fixed before sampling. A replacement policy draws from b, then keeps the action or takes a fresh draw from e with probability depending on the stage, state and drawn action. Every replacement policy has exact linear action values at all pairs in known d-dimensional features, with public norm bounds. The target probabilities and features are available at queried states. A supplied Cₑ bounds the ratio of target to logger state-action laws at each stage. The data omit logger probabilities and give no access to the dynamics.

$$
\Pr\{|\widehat J-J(e)|\le\varepsilon\} \ge 1-\delta,\qquad N=\widetilde O(C_e H^5 d/\varepsilon^2)
$$

Is there a uniform guarantee at this trajectory count for positive ε at most H and failure probability δ between zero and one? The count may include logarithms in the public parameters and 1/δ. The authors suggest reusing trajectories across stages to save the factor of H. The displayed rate makes that improvement explicit and allows any estimator from the stated data.

## What the evidence establishes

- **Zhao & Qin · 17 Dec 2026** · [Theorem 3.1 and Corollary 3.2, p. 6](<https://arxiv.org/pdf/2612.28655v1#page=6>) — A backward estimator using independent trajectory blocks needs Õ(CₑH⁶d/ε²) trajectories. The authors report a Lean formalization of this statistical guarantee.
- **Zhao & Qin · 17 Dec 2026** · [Section G.1, Equation 32, p. 28](<https://arxiv.org/pdf/2612.28655v1#page=28>) — A subclass with one feature and a parameter norm bound of max(1,H−1) needs order CₑH² log(1/δ)/ε² trajectories for ε at most max(1,H−1)/8 and δ at most 1/4.
- **Li & Jiang · 23 Oct 2026** · [Corollary 10 and Theorem 1 on p. 5, p. 9](<https://arxiv.org/pdf/2605.06474v3#page=9>) — Q-MMR gives a data-dependent certificate under target action-value realizability. Its population rate uses a generalized leverage condition and depends on norms of population weights propagated by projected dynamics.
- **Duan et al. · Jul 2020** · [Theorem 2 and Assumptions 1–2 on p. 3, p. 4](<https://proceedings.mlr.press/v119/duan20b/duan20b.pdf#page=4>) — A linear estimator attains a sharp leading error term using data from independent episodes under Bellman closure and covariance assumptions.

A rate under Bellman closure or known logger action probabilities uses additional structure or information.

## Source

Yanxiao Zhao, Xiaolin Qin · [Safe to Switch: Target-Covered Off-Policy Evaluation via Policy Replacement](<https://arxiv.org/pdf/2612.28655v1#page=9>) · arXiv 2612.28655v1 · Section 6, Scope and further questions, p. 9.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-081) · [All questions](../../../README.md)

# Can linear features give square-root regret and constraint violation?

FRL-102 · Revision 1 · Open question · Posed 12 May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-102.html)

Learning theory › Constrained online learning · Continuing linear CMDPs · Regret and cumulative violation

A learner following one continuing trajectory has to earn reward while keeping an average constraint. Can a low-dimensional model match the square-root dependence on time available in tabular models?

## Formulation

Take a finite weakly communicating constrained MDP with known d-dimensional features φ of Euclidean norm at most one. The unknown transition law is P(s′|s,a) = φ(s,a)ᵀψ(s′), with ψ(s′) nonnegative and the Euclidean norm of its sum at most √d. The known deterministic reward r and utility g are linear in φ with parameter norms at most √d and lie in [0,1]. A stationary policy exceeds the utility budget b by a known positive margin in average gain from the starting state. Assume an optimal stationary policy with state-independent reward and utility gains and known bias spans. The learner observes a single unreset trajectory. Let Rₜ sum the shortfalls from the optimal feasible reward gain and Vₜ sum b−g(sₜ,aₜ) over the observed steps.

$$
\Pr\{R_T\le\widetilde O(\sqrt T),\ V_T\le\widetilde O(\sqrt T)\}\ge1-\delta
$$

For every instance, target horizon T and confidence level δ, can a polynomial-time learner obtain both bounds on the same trajectory with probability at least 1−δ? As an editorial convention for a linear-model rate, the suppressed factors may depend polynomially on feature dimension, action count, inverse margin and relevant bias spans, with at most logarithmic dependence on the number of states. The horizon and confidence level may be supplied to the learner.

## What the evidence establishes

- **Yu et al. · 12 May 2026** · [Theorem 2, p. 10](<https://arxiv.org/pdf/2605.11586v1#page=10>) — Primal–dual clipped value iteration obtains both high-probability bounds with a leading time exponent of two-thirds and no polynomial state-count factor.
- **Yu et al. · 30 Sept 2026** · [Theorem 2, p. 9](<https://arxiv.org/pdf/2609.39093v1#page=9>) — State augmentation attains simultaneous square-root regret and violation bounds in the tabular case. The bounds include a quadratic state-count factor.
- **Ghosh et al. · May 2023** · [Theorem 1, with Theorem 2 on p. 7, p. 5](<https://openreview.net/references/pdf?id=3xwLZYGeP#page=5>) — An inefficient policy search attains square-root time dependence. An efficient method with additional assumptions gives a three-quarters time exponent for both bounds.
- **Hong & Tewari · Jul 2025** · [Theorem 3.6 and complexity analysis on p. 9, p. 8](<https://raw.githubusercontent.com/mlresearch/v267/main/assets/hong25g/hong25g.pdf#page=8>) — Deviation-controlled value iteration attains square-root regret and state-count-independent computation for unconstrained average-reward linear MDPs.

The metric is aggregate signed violation on one continuing trajectory. Requiring feasibility at every step changes the problem.

## Source

Kihyun Yu, Seoungbin Bae, Dabeen Lee · [Learning Infinite-Horizon Average-Reward CMDPs via State Augmentation](<https://arxiv.org/pdf/2609.39093v1#page=13>) · arXiv 2609.39093v1 · Section 6, Conclusion, with Appendix F on p. 42, p. 13.

[Original formulation · May 2026 preprint, p. 12](<https://arxiv.org/pdf/2605.11586v1#page=12>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-102) · [All questions](../../../README.md)

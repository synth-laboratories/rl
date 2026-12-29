# Which oracle is being counted?

Reviewed 29 December 2026. This is a scoped comparison of the proposed claims with the source questions and related work. Priority is unestablished and human review is pending.

## Source and rate

[Xie, Cheng, Jiang, Mineiro and Agarwal](https://arxiv.org/pdf/2106.06926v6#page=5) give a version-space result in Theorem 3.1 and analyze pessimistic soft policy iteration in Theorem 4.1 on [page 9](https://arxiv.org/pdf/2106.06926v6#page=9). The iteration count and the induced policy class both enter the analysis. The version space and the regularized critic objective involve coupled predictions.

[Cheng, Xie, Jiang and Agarwal](https://arxiv.org/pdf/2202.02446v2#page=5) give the comparator-state policy oracle in Definition 4 and the informal cube-root result in Theorem 5. [Page 6](https://arxiv.org/pdf/2202.02446v2#page=6) discusses the square-root result for the constrained version and the role of policy complexity. The catalogue progress note labels a different theorem. Neither paper states the two precise access models of §§6–7. The extension at the end of §7 covers the deterministic initial state and behavior occupancy convention, as well as the general sampling convention in the catalogue.

## What is already known

[Nguyen-Tang and Arora, Algorithms 1–3](https://arxiv.org/pdf/2401.03301#page=8) use a multiplicative-weights actor and study the statistical effect of regularized optimization, version spaces and posterior sampling. Their Algorithm 3 on page 9 specifies a coupled empirical critic objective. [Golowich and Moitra, Appendix A](https://arxiv.org/pdf/2406.11686#page=38) discuss the improved statistical exponent for the generated policy class. Their own results address computational efficiency for linear function approximation under low inherent Bellman error. No claim here relies on the cube-root rate being the best known statistical guarantee for a regularized critic.

[Liu et al., Theorem 4.4](https://arxiv.org/pdf/2305.18258v3#page=17) analyze the model-free MAC criterion with partial coverage. The [proof discussion on page 18](https://arxiv.org/pdf/2305.18258v3#page=18) uses the same cancellation of a linear coverage error by a quadratic residual as the passage from (3) to (13). This statistical argument is prior work. That theorem assumes global maximin optimization and uses trajectory data. The supervised implementation on independent transitions and the policy matching step in §5 are separate issues.

[Li, Zhang and Jiang](https://arxiv.org/pdf/2602.23811#page=14) already identify contextual coupling as an obstacle for standalone policy parameterizations. [Proposition 2](https://arxiv.org/pdf/2602.23811v6#page=5) gives a lower bound for local updates as defined in that paper. Their [Appendix B](https://arxiv.org/pdf/2602.23811#page=15) explains what they require from the pessimistic critic oracle. The proposed negative result addresses arbitrary learners with additive supervised access, including unrestricted output policies. The joint positive reduction assumes a greedy selector and explicitly implements the matching step. This leaves policy classes with additional useful structure open to other approaches.

## Related reductions

[Wang et al.](https://proceedings.mlr.press/v238/wang24a.html) study oracle-efficient pessimism for contextual bandits, where a decision has no second policy-dependent decision downstream. [Rohatgi and Foster](https://proceedings.mlr.press/v291/rohatgi25b.html) give a broader oracle taxonomy and distinguish one-context and two-context regression for reward-free exploration under different access models. The distinction between one and two contexts is prior work. The construction here concerns a fixed offline batch, exact Bellman closure, and a covered comparator. It uses a role permutation at the root, a single terminal bit and a balancing of ordinary policies by changing the transition probabilities. The oracle proof tracks successively exposed rows even when supervised objectives may be arbitrarily long.

These comparisons do not rule out independent earlier solutions, or reductions in richer models. The proposed obstruction gives no lower bound for arbitrary access to the source of an explicitly parameterized class.

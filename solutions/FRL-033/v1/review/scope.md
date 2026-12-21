# Scope review · FRL-033 v1

The exact equivalence concerns [revision 1](../../../../questions/FRL-033/v1/). The research question in the dissertation is broader. The finite certificate applies at every fixed positive lag. The faster rectangle test assumes pairwise dominance. Neither conclusion supposes that maximizers are unique.

## Conventions that affect the theorem

The behavior policy and its invariant distribution have full support. The encoder samples independently at the two endpoints, even on a return to the same state. Aliasing means equality of complete code distributions. Observing one ambiguous symbol need not identify a state. An encoder maximizing a different prediction loss may make different distinctions.

The initial action is forced. State rewards start at the next state with coefficient one. If the current state earned an arbitrary reward first, two states with identical controlled transitions could have different values. Continuing in the original state space also matters. Planning with codes alone would need another argument.

## What Lean checks

- [Lines 24–31](../lean/Solution.lean#L24-L31) define a stochastic matrix. [Lines 424–467](../lean/Solution.lean#L424-L467) establish existence and uniqueness of the discounted Bellman fixed point. [Lines 534–772](../lean/Solution.lean#L534-L772) give discounted values by optimization over nonnegative state-action flows. Marginals of every history-dependent continuation satisfy these balance equations by total probability. The proof supplies an attaining deterministic Markov continuation and bounds every feasible flow. The elementary translation from random histories to flows is in prose.
- [Lines 776–867](../lean/Solution.lean#L776-L867) define lagged action data by recursion, the two independent draws, conditional information, forbidden pairs and finite certificates. [Lines 870–1343](../lean/Solution.lean#L870-L1343) prove the enclosure, control equivalence, both directions of the general test and its specialization to the lagged data. Allowing any nonnegative initial weights and any nonempty alphabet in this part includes the required setting. The interpretation of the entropy difference as conditional information follows the usual finite definition.
- [Lines 1345–1430](../lean/Solution.lean#L1345-L1430) specify the posterior factorization, positive scales, penalty, equality conditions and pair test. On the board law take the initial weights to be $\mu$, the state kernel to be $T^k$ and the posterior to be $w$ from the manuscript. The factorization and prior identity follow by summing the joint law. Choose an arbitrary probability row wherever the conditional event has probability zero.
- [Lines 1432–2032](../lean/Solution.lean#L1432-L2032) prove the quantitative inequalities, including the strict equality condition on the prior side. [Lines 2034–2204](../lean/Solution.lean#L2034-L2204) combine them into the stability bound, the characterization of all maximizers and the finite decision under dominance.
- [Lines 2206–2355](../lean/Solution.lean#L2206-L2355) give the affinity bound and the explicit binary law. Here false denotes $0$ and true denotes $1$. The reference encoder separates the two states. The formal lower bound holds against every encoder on that alphabet. The decimal illustration follows by arithmetic.
- [The final comparisons](../lean/Solution.lean#L2357-L2375) check nine named propositions and print their axiom dependencies. The file includes earlier control and entropy arguments used in the passive prediction case, FRL-034. Those earlier propositions receive no new credit here.

## Limits

The certificate quantifies over a natural-number resolution. Each resolution requires finitely many comparisons, possibly very many. Lean establishes equivalence over real numbers. The argument for checking rational comparisons by integer products is in prose. The rectangle method needs enough codes to represent singleton states. Its dominance assumption is sufficient and carries no necessity claim. The stability result concerns the true joint distribution. No convergence rate for training, sample complexity, or solution to the partially observed case follows.

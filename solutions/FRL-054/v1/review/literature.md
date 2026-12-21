# Earlier results and the open question

[Merlis, January 2026, §6](https://arxiv.org/pdf/2601.10418v1#page=8) proposes hardness of finding optimal values for a rolling model predictive controller. The [revised conclusion](https://arxiv.org/pdf/2601.10418v2#page=10) retains the conjecture. [Claim I.1](https://arxiv.org/pdf/2601.10418v2#page=41) shows that a class of local value calculations can perform exponentially poorly, even in examples where a globally chosen table achieves the optimum. Poor performance of a local method leaves the global optimization question.

## The ordering problem is classical

[Karp, Main Theorem, problem 8](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf#page=14) establishes completeness of Feedback Arc Set. [Hochbaum and Levin, §5](https://hochbaum.ieor.berkeley.edu/html/pub/MS-pub2006-pairwise-ranking.pdf#page=7) discuss ranking by minimizing reversals of pairwise preferences. The graph optimization used here is an instance of this well-known problem. [Agrawal and Devanur, supplement §C](https://www.nikhildevanur.com/pubs/NIPSLinContextualSupplement.pdf#page=1) also prove hardness of finding the best linear policy given general action contexts.

Those results motivate a precise objection. A score table induces preferences, so a general hardness theorem for ordering might already apply. For this controller one must still realize the preferred comparisons through the payoffs of a known process. Simply choosing between two coin states with identical payoffs gives no reward for respecting an ordering. Here the ability to choose again after an observation gives a fixed advantage. A second context prevents the common safe score from defeating the ordering. The [manuscript](../manuscript.md) gives both directions of that translation.

## Learning a planning objective

[Sorg, Singh and Lewis, p. 2](https://web.eecs.umich.edu/~baveja/Papers/SorgSinghLewisAAAI2011.pdf#page=2) describe choosing a leaf heuristic by the expected objective return it induces. [Jain et al., pp. 4–5](https://proceedings.mlr.press/v144/jain21a/jain21a.pdf#page=4) optimize rollout performance through a surrogate MPC cost. [Baltussen et al.](https://arxiv.org/pdf/2611.03401v1#page=1) analyze iteration over terminal costs in structured control problems, including a Riccati contraction for linear quadratic regulation. These are antecedents for the optimization objective and methods for particular settings.

## Changing the planner changes the reduction

[Pla et al., Theorem 2](https://arxiv.org/pdf/2510.19372v3#page=7) and [the fixed-discount extension, Theorem 1](https://arxiv.org/pdf/2609.11807v2#page=4) address unrestricted policies with transition previews. The [later proof](https://arxiv.org/pdf/2609.11807v2#page=12) uses a simultaneous random tuple. Applying such a result here would require both a polynomial explicit listing of outcomes and a controller representable by the permitted table. [Lu et al., Theorem F.2](https://arxiv.org/pdf/2610.32887v2#page=53) study hardness for open-loop planning with stochastic outcomes. The present comparison relies on a new observation before the second choice.

Two model-assisted searches through 21 December 2026 checked the author’s versions and citations, planning with previews, leaf evaluation, MPC cost design, ranking, linear decision rules, and publicly indexed AI and formal results. We found no earlier proof for this precise combination of assumptions. Search coverage is incomplete. This submission makes no priority claim.

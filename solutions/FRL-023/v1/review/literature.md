# Prior work · FRL-023

## What we owe to the source

Li, Cai, Chen, Wei and Chi’s [Theorem 3 and Remark 8](https://arxiv.org/pdf/2102.06548v4#page=10) give the lower bound for constant and rescaled-linear schedules and raise the arbitrary-rate question. A restricted lower bound was already in [version 2, Theorem 2](https://arxiv.org/pdf/2102.06548v2#page=7). [Section 4.3 of version 4](https://arxiv.org/pdf/2102.06548v4#page=14) supplies both the hard example and the mechanism of maximization bias used here. We remove the unused stochastic one-action state.

The earlier bound contains a factor $1/\log^2 T$. Its [appendix](https://arxiv.org/pdf/2102.06548v4#page=36) invokes a separate minimax comparison outside the regime $\log T\le D$. The present proof treats the full range $T\ge D^2$ on one model per discount for all predetermined common rates. The stopped-sum estimate makes no smoothness assumption on the schedule.

## Closest comparisons

- [Wainwright, Figure 2](https://arxiv.org/pdf/1905.06265#page=14) gives empirical evidence on horizon dependence for particular schedules. [Chi, Chen and Wei, Theorem 4](https://arxiv.org/pdf/2507.14444#page=11) and [Chen et al., Theorem 4.7](https://arxiv.org/pdf/2610.41903v1#page=79) retain the two rate families.
- [Salgia and Chi, Theorem 1](https://arxiv.org/pdf/2408.16981#page=7) concern federated Q-learning. [Peng, Section 6](https://arxiv.org/html/2610.13901v1#S6) separates predictable exploration from a statistical lower bound for a constant rate chosen with pilot information in an asynchronous setting.
- [Wille et al., Theorem 9](https://arxiv.org/pdf/2612.27450#page=14) allow broad choices of steps for inner iterations with frozen targets. Here the random maximum changes the target after every round.
- [Ma and Chen](https://arxiv.org/abs/2608.10418) study arbitrary predetermined steps for gradient descent. That result does not establish the synchronous Q-learning claim.

## Scope of the search

On 20 and 21 December 2026 we searched by source, authors, risk, schedule, synchronous updates and lower bounds, including preprints and indexed AI and Lean results. Forward-citation indexes were partly rate-limited. We found no matching solution among the materials checked. Priority remains unestablished.

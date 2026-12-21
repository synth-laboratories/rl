# Prior work · FRL-031

## The question and the closest special case

[Rajaraman, Han, Yang, Ramchandran and Jiao, Theorem 5](https://arxiv.org/pdf/2102.12948v1#page=10) learn a policy with order $1/N$ bias for a specified state and time. [Section 6](https://arxiv.org/pdf/2102.12948v1#page=13) poses the simultaneous question. [Appendix A.4, equation (55)](https://arxiv.org/pdf/2102.12948v1#page=24) already gives a simultaneous logarithmic upper bound in a particular four-state example. [Rajaraman’s 2025 dissertation, Theorem 4.2.1](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2025/Archive/EECS-2025-142.pdf#page=52) retains a target coordinate. Our example gives a lower bound in a growing family of known models.

## Which comparisons could change the conclusion?

- [Theorem 3 of the original paper](https://arxiv.org/pdf/2102.12948v1#page=8) concerns regret with positive probability. A realized error can have either sign. Such a theorem alone cannot establish this bias obstruction.
- [Swamy et al., Theorem 6](https://arxiv.org/pdf/2205.15397v5#page=24) analyze imitation gaps through replay estimation with dependence on horizon and dimension. [Foster, Block and Misra, Theorem 2.1 and Corollary 2.1, equation (7)](https://arxiv.org/pdf/2407.15007v2#page=7) give a fast finite-class guarantee. The logarithm of the number of possible experts in the example grows with the tree.
- [Xu et al., UAI 2023](https://arxiv.org/pdf/2306.06563#page=5) study occupancy estimation and adversarial matching with a different loss. Unbiased estimation of a vector of frequencies alone would not produce the required policy.

## Limits of the search

The search through 21 December 2026 covered the paper and dissertation, citations available through public indexes, related imitation and occupancy results, public proof repositories and AI-generated answers. We found no matching result in the sources checked. Index coverage was incomplete. The proof uses familiar missing-observation and paired-alternative arguments. We make no priority claim for them or for the result.

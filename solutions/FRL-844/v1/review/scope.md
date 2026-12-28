# What the submission covers

The [primary result](../manuscript.md) solves the supplied finite-model version of the interval-regret question in [Liu, Sun and Zheng, Appendix I](https://arxiv.org/pdf/2604.12086v1#page=59). The fixed reference is a feasible policy on the same MDP. The proxy is standardized under its normalized occupancy. Reward classes are nonempty, have the given mean and positive standard deviation, and enforce exact correlation. The benchmark and candidate each receive their own worst reward at that correlation.

The proof uses a known model and stationary randomized policies on the reference support. It gives second-order cone programs for intervals of one sign, a crossing construction for signed intervals, and an angle grid with an error bound. The two active scenarios certify the value. An arbitrary minimizer against those scenarios need not come with a guarantee over the entire interval. The construction specifies a choice that does.

## Supplementary gradient result

The simulator analysis assumes fresh restarts, observable state-action identities, exact standardized proxy scores and current trajectory likelihood scores. The gradient is for a supplied correlation at differentiability points, with additional qualifications for regret. The algorithm samples the reference. It avoids a density table, yet still obtains information on visitation probabilities from collisions. The costs and variances are pointwise, with no uniform bound near the singularity. No hidden reward samples are used.

## What Lean checked

[Lean](../lean/Solution.lean) checked 24 named statements with [type and axiom reports](verification.json). A separate run reproduced the record. The checks include scalar endpoint comparisons, the crossing and its two-scenario lower bound under the stated hypotheses, the signed example and its unique optimum, finite collision and cancellation identities, and inequalities used for the gradient limitations.

The manuscript supplies the occupancy geometry, compactness, optimization algorithms, probability laws, differentiation, summability, and statistical impossibility arguments. Human review remains pending.

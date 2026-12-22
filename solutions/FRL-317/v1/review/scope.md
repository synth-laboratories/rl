# Does the certificate cover the ordinary sample-mean decision?

**Yes.** The [final declaration](../lean/Solution.lean#L2098-L2106) bounds the probability that the recommended label is wrong. It uses both observed sample means at their actual adaptive counts and assumes the assignment identity and fixed-prefix laws below.

## What is checked

- [Observations and decisions](../lean/Solution.lean#L1798-L1884). Two samples per arm are followed by one adaptive draw at a time. Each empirical variance uses divisor $k$. The [allocation probabilities](../lean/Solution.lean#L34-L46) use the square roots of the clipped variances.
- [Count and prefix inequalities](../lean/Solution.lean#L2012-L2048). Lean derives count tails, concentration of empirical variance at deterministic prefixes and the Gaussian tail for comparing means at a fixed split.
- [Combining bounds](../lean/Solution.lean#L2050-L2096). The formal argument combines allocation concentration with a union over fixed splits. It needs no independence between a realized count and a sample mean.
- [Recommendation and limits](../lean/Solution.lean#L1950-L2003). For every positive $r<1/[2(\sigma_1+\sigma_2)^2]$ there is a gap neighborhood such that for every fixed positive gap $\Delta$ in that neighborhood, eventually $p(T,\Delta)\le\exp(-T\Delta^2r)$. Both best-arm labels and either fixed tie label are allowed.

## What the paper supplies

The [model assumptions](../lean/Solution.lean#L1876-L1884) include draws with the correct conditional probabilities on each history event, [chi-square moment generating functions](../lean/Solution.lean#L1554-L1563) for prefix variances and [product Gaussian laws](../lean/Solution.lean#L1709-L1717) via moment generating functions for centered fixed-prefix means. Section 2 of the [paper](../manuscript.md) verifies these hypotheses using independent streams, fresh uniforms and the Gaussian density. Lean starts from these identities and their integrability conditions.

Taking logs and then the budget and gap limits in order yields the [archived conjecture](../../../../questions/FRL-317/v1/). The final conversion to lower limits, sharper relative-error theorem and matching upper bound on this rule’s exponent are written arguments. Changing the clipping bounds with the budget or using non-Gaussian rewards would require further analysis.

A separate model session reconstructed the 105,064-byte file from 17 fragments and reproduced [all eight declaration comparisons and axiom reports](../lean/Solution.lean#L2109-L2125) with a pinned compiler and shared prebuilt dependencies. It did not rebuild those dependencies. Human review and priority assessment remain pending.

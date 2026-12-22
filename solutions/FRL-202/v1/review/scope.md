# What the two Lean bounds measure

The [question](../../../../questions/FRL-202/v1/) asks for the expected gap of one recommendation from an independent log. A single [Lean theorem](../lean/Solution.lean#L15405-L15457) bounds the minimax risk on both sides using the same risk definition and the same function of the logging probabilities. The assumptions are $A\ge2$, $n\ge1$, $1\le K<A$, positive probabilities and total probability one.

## From data to loss

- [Admissible mean vectors](../lean/Solution.lean#L13422-L13451) have entries in $[0,1]$ and an attained maximum. Exactly $K$ entries are strictly below it. A positive gap can be arbitrarily small.
- [Noise and observations](../lean/Solution.lean#L13654-L13752) use one common centered probability law on the reals. The [exponential moment condition](../lean/Solution.lean#L5664-L5669) gives variance proxy one. Each draw combines the logging law with an independent noise draw and adds the selected mean. The learner sees the ordered action and reward pairs.
- [Worst-case loss](../lean/Solution.lean#L13741-L13760) takes a supremum over the permitted models at a fixed rule. The [minimax definition](../lean/Solution.lean#L13876-L13910) then takes the infimum over measurable rules, allowing an independent probability seed. The log and recommendation randomness both enter the expectation.
- [Grouping by expected count](../lean/Solution.lean#L11660-L11688) uses integer powers of two and a separate rare group. The [two demand tests](../lean/Solution.lean#L1281-L1309) determine a supremum. The [scale and logarithmic factor](../lean/Solution.lean#L13815-L13834) use the known logger and sample size. No observed count replaces its expectation in the definition.

## Where the rates come from

The [lower bound](../lean/Solution.lean#L14718-L14750) includes a Gaussian noise construction, comparison of two mixtures, a bound on the loss of a data-dependent recommendation and a reduction to exactly $K$ inferior arms. The [upper bound](../lean/Solution.lean#L15342-L15404) includes the probability model and implementation of the randomized recommendation rule. Both cover the full stated parameter range. The two numerical constants are far apart. The logarithmic factors may be improvable.

The [paper](../manuscript.md) adds calculations for uniform logging, a three-arm comparison with explicit constants and a finite procedure for evaluating the scale. Those illustrations have no separate Lean targets. The formal theorem makes no claim about unknown logging probabilities, adaptive sampling, an unknown number of optima, fixed mandatory gaps or correlated noise.

A separate model session reconstructed all 78 source components into a byte-identical file and reproduced the three target comparisons and axiom reports. The replay used a pinned Lean compiler and shared prebuilt dependencies. It did not rebuild those dependencies. A successful replay checks the declarations. Their correspondence to the source question and the assessment of earlier work remain open to human review.

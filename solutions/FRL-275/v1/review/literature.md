# What earlier results establish

Štrupl, Szehr, Faccio, Ashley, Srivastava and Schmidhuber identify the unresolved general case in [the February 2025 preprint](https://arxiv.org/pdf/2502.05672v1#page=84) and [the November revision](https://arxiv.org/pdf/2502.05672v2#page=84). The [archived question](../../../../questions/FRL-275/v1/) takes the policy accumulation points at each fixed kernel before sending the transition noise to zero.

## Finite updates and reset coverage

[Theorem 16](https://arxiv.org/pdf/2502.05672v2#page=34) controls any fixed number of updates. The authors discuss the dependence on iteration count [on p. 40](https://arxiv.org/pdf/2502.05672v2#page=40) and illustrate deterioration after early progress in [Example 3](https://arxiv.org/pdf/2502.05672v2#page=97). The [earlier stochastic example](https://arxiv.org/pdf/2205.06595v1#page=4) already shows that the iteration can behave badly in a stochastic environment. Fixed stochasticity and finite-time deterioration leave the order of limits here undecided.

The same authors connect stability to initial coverage. [Lemma 22](https://arxiv.org/pdf/2502.05672v2#page=46), [Theorem 25](https://arxiv.org/pdf/2502.05672v2#page=49) and [Corollary 27](https://arxiv.org/pdf/2502.05672v2#page=54) include quantitative comparisons involving the mass of the starting distribution. [Theorem 31](https://arxiv.org/pdf/2502.05672v2#page=64) gives a separate result with unique optimal actions. [Theorem 34](https://arxiv.org/pdf/2502.05672v2#page=73) covers an update with persistent exploration. Our original example uses no such mixture. Adding a direct start at X in §7 of the [paper](../manuscript.md) still leaves the critical command in Y absent from reset. We compute an exact local threshold in that family.

## Why success conditioning can behave differently

[Eysenbach, Udatha, Levine and Salakhutdinov, §3.2](https://arxiv.org/pdf/2206.03378v2#page=5), identify averaging across tasks as a source of failure in outcome-conditioned behavioral cloning. In their example performance can decline under repeated updates. That mechanism matters here. A switch chosen by a policy trying to stay blue contributes data to the policy for reaching green.

[Russo](https://arxiv.org/pdf/2601.18175v2#page=4) studies conditioning on binary success as policy improvement. [Brun and Sun, equation (6)](https://arxiv.org/pdf/2610.03642v1#page=3) analyze a policy update proportional to the current action probability times its value. That update uses the policy and success criterion for the same task. The all-segment distribution in this submission also includes examples from trajectories with a different goal. [Karwowski and Douglas, §5](https://arxiv.org/pdf/2510.06545v2) study related repeated conditioning and the interaction of iteration and temperature. The parameter taken to zero here changes the transition kernel.

## Related evidence on forgetting

[Bonin, Strickland and Durand](https://arxiv.org/pdf/2609.26918v1) report losses of preference coverage in multi-objective reinforcement learning with hindsight relabeling. In their [abstract](https://doi.org/10.2139/ssrn.7513272), Shen, Li and Zhao describe evaluating different goal queries under narrowing training exposure in offline learning. They investigate retaining a share of broader training queries. We could verify only the abstract for this comparison. These results motivate evaluating individual commands and varying their frequency. Our calculation uses the exact population law of fresh episodes, and derives a first-crossing time and an intervention threshold for the specified finite example.

The search through 22 December 2026 considered published papers, preprints, citation links, recent public deposits and targeted searches for model-generated results and formal proofs. We found no earlier resolution matching the policy statement and order of limits here. Incomplete indexing, removed deposits and differently named algorithms limit the search. We make no priority claim. Human technical review is pending.

# What the regret proof covers

The [archived question](../../../../questions/FRL-432/v1/) fixes $K,A,T$ with $1\le A<K\le T$. The learner knows those three integers. Exactly $A$ arms share the highest mean. The performance measure is expected cumulative pseudo-regret over the same $T$ pulls. The guarantee includes arbitrarily small positive gaps and allows unbounded rewards with means in $[0,1]$ and independent centered 1-sub-Gaussian noise. We use a fixed reward law per arm.

## What Lean checks

The [ten targets](../lean/Solution.lean#L2908-L3010) include the following statements.

- [Adaptive choice](../lean/Solution.lean#L787-L967). The position selector is measurable, maximizes its score and is nonanticipating. Changing rewards it has yet to consume cannot change its current choice.
- [Control of errors](../lean/Solution.lean#L2949-L2971). A one-position estimate bounds the total upward charges and the squared shortfall. A deterministic comparison uses either the full horizon or the sum of allowances over suboptimal positions.
- [Upper bound](../lean/Solution.lean#L2094-L2161). For every allowed collection of reward laws, the integral under independent rows, averaged over random label lists, is at most $1{,}000{,}000{,}001{,}000$ times the benchmark.
- [Lower bound](../lean/Solution.lean#L2797-L2837). For every valid action kernel on binary histories, there exist Bernoulli means with exactly $A$ best arms attaining at least $1/128$ times the benchmark. The proof checks the [count transfer inequality](../lean/Solution.lean#L2454-L2469), the [Bernoulli moment condition](../lean/Solution.lean#L2848-L2900) and both parameter regimes. The all-fair comparison process is auxiliary.
- [Combined statement](../lean/Solution.lean#L2998-L3010). Lean proves the benchmark identity and joins the upper and lower certificates. These two experiments have different data types. The ordinary minimax statement follows after the written identifications below.

## Two written identifications

**From virtual positions to actual pulls.** A virtual position is private memory. Its label is an arm index sampled by the learner. The learner may remember which copy of a label it used, even though the environment sees only a physical action. Conditional on the label list and any fixed prefix of position choices, the event of making these choices with previous observations in given Borel sets depends only on previously consumed tape entries. The next unused draw from the selected physical arm therefore has the same transition law as the next unused draw from its virtual row. Induction over action prefixes gives equality of the observable laws. This does not require two copies of an already observed reward to be independent. Each new observation costs one pull. The analysis uses hypothetical entries for positions that were never sampled.

**From arbitrary private randomness to action kernels.** A learner's full random seed can be drawn at the start, independently of the rewards. For a prescribed finite action and binary reward history, the probability of seeing that history and having a seed in a given set factors into the compatible seed mass and the product of the specified Bernoulli probabilities. Those reward factors cancel when conditioning on the history. Thus the distribution of the next action comes from one environment-independent family of history kernels on all histories with positive mass. The constructed Bernoulli means lie strictly between zero and one. Histories of zero compatible seed mass can use any common normalized row. This justifies the quantifier over the history strategies in the lower proof. The argument in [Section 6](../manuscript.md) applies even to a learner that would accept real-valued rewards.

Together with the two finite-model bounds this gives matching upper and lower orders for the class in the question. The result leaves open other objectives, including computationally optimized implementations, simultaneous adaptation to unknown $A$, high-probability bounds and optimal numerical constants.

# Scope of the anonymous-payment guarantee

**Yes.** The proposed algorithm satisfies the [bounded-lag question](../../../../questions/FRL-407/v1/question.json) under the archived independence assumptions, from any starting state. It observes each transition, uses the supplied horizon and lag cap, and needs no diameter input or episode reset. Rewards are aggregated across every originating state and action. The quantity controlled is regret for generated totals, including any part paid after the horizon.

The leading time exponent is optimal for a class allowing two actions. The lag term is additive in the displayed upper bound. The two examples yield matching time and lag dependence up to logarithms with fixed remaining parameters. They do not establish optimal dimension factors. The learner's search over linear programs can be exponential. The weighted-tail extension retains the pathwise tail condition and independence of generated rewards from transitions.

## What Lean checks

The [Lean file](../lean/Solution.lean) and its [verification record](verification.json) contain 38 named checks.

* Payment conservation, a discrepancy interval given bounds on the two endpoint balances, and confidence-set disagreement.
* Positive quadratic energies, a rank-one determinant identity, counting bounds and leverage overshoot.
* The aggregate reward estimate, sums over visits, a Bellman step, and arithmetic for high-probability and expected losses.
* Information and regret inequalities for the two lower examples.

The [manuscript](../manuscript.md) proves the weighted-tail bound, probabilistic conditioning and union bounds, existence and measurability of the optimistic planner, the diameter argument, the full regret decomposition and the probability change of measure. Two model reviews checked the conditioning, planning and lag accounting. Human technical review is pending.

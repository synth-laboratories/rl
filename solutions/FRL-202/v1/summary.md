# What a log tells us when several actions are optimal

The smallest sampling probability can miss the difference between learning and a permanent error. The [answer to FRL-202](../../../questions/FRL-202/v1/) uses the expected number of observations of **each** arm. Two tests on these counts give the worst-case expected loss of one recommendation up to logarithmic factors.

## Three arms, two winners

Suppose a learner knows exactly two of three arms have the highest mean. A log contains 513 independent observations. Compare two ways to spend them.

| Expected observations | What the learner can infer |
| --- | --- |
| 1, 256, 256 | At least one of the two well-sampled arms is optimal. Comparing just those two is enough. |
| 1, 1, 511 | The well-sampled arm could be the only inferior one. Some logs show no other arm at all. |

Both designs have the same sample budget and the same probability of observing their rarest arm. Now let the budget grow while each rare arm still gets one observation in expectation. In the first design the worst-case loss decreases like the inverse square root of the budget. In the second it stays bounded away from zero. The [paper](manuscript.md) proves those two claims directly with numerical bounds.

## When the winners are spread across groups

We group arms that receive similar expected numbers of observations. A group can be useful on its own if it contains too many arms for an adversary to hide enough bad ones. The first test checks this possibility.

A second possibility arises when several groups each get enough data in total. The learner can discard clearly inferior arms within each group, then use fresh observations to estimate the reward of choosing uniformly from the survivors. It may be possible to compare these averages accurately even when ranking individual arms is hard. The second test asks how many inferior arms it would take to spoil all such groups together.

The lower bound shows why both tests matter. It constructs reward models with very similar log distributions whose good recommendations differ. In every admissible model exactly the prescribed number of arms are inferior.

The [Lean proof](lean/Solution.lean) checks the two-sided bound for every sample size, positive logging distribution and admissible number of inferior arms. The [scope note](review/scope.md) explains the assumptions. Both the formal statement and its interpretation await human review.

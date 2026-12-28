# Which policy limits regret when the proxy’s correlation with true reward is unknown?

For a nonnegative interval, compare the two endpoints. At each endpoint compute the best return against its own worst-case hidden reward. Choose a policy that minimizes the larger shortfall from those two benchmarks, breaking ties in favor of a higher proxy score and smaller residual. This policy protects against **every** intermediate correlation. Reflect the proxy if all correlations are nonpositive.

If the interval crosses zero, two correlations still certify the answer, but one may lie strictly inside the interval. A two-action example illustrates the difference. On \([-1,1]\), checking just the endpoints suggests choosing the first action with probability \(1/2\). The unique minimax choice is \(15/32\). An active interior correlation is \(-15/17\).

The [manuscript](manuscript.md) constructs the policy and an approximation certificate for known finite dynamics. A separate result uses independent simulator rollouts to estimate fixed-correlation policy gradients without storing an occupancy table. It permits a random, unbounded number of samples, with finite expected cost and finite variance at each smooth instance.

[Earlier work](review/literature.md) · [Formal checks and limitations](review/scope.md) · [Worked example](exercise.md)

Human review is pending. No priority claim is made.

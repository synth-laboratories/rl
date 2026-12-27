# FRL-781 · When Bellman backups preserve policy-cover guarantees

Zero comparator transfer error can coexist with a bad greedy value estimate. The manuscript gives failures for specified least-squares value iteration, linear Q-learning and globally optimistic recommendation rules. It also proves an exact criterion for a fixed projected max recursion. Every attainable greedy occupancy must be invariant under its layer's projection if the recursion is to be safe against all outside options and rewards. [Manuscript §§2–4](manuscript.md)

A hybrid learner uses actual empirical Bellman evaluation inside incremental policy-cover exploration. With a uniform bound on transfer errors at its included solver steps, it attains inverse-square sample cost in the accuracy, at fixed effective horizon, radius and finite feature dimension up to logarithms. The comparator is fixed independently of the data. An inverse-square lower bound holds even at zero transfer error. A separate pooling construction preserves the exact fits of the original run batch by batch, without a claim of improved sample cost for that run. [Manuscript §§5–10](manuscript.md)

See the [formal scope](review/scope.md), [exercise](exercise.md) and [literature review](review/literature.md). Human technical review is pending. Priority remains unestablished.

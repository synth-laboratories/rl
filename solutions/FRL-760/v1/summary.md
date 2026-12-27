# FRL-760 · The cost of trusting a proxy

A reward proxy can erase a real improvement without ever reversing a strict preference. That distinction matters when the optimizer can return any policy tied for first.

Consider every pair of policies the learner can actually reach. Orient each difference of their discounted visit counts in the direction of higher true reward. A proxy is unhackable exactly when it assigns a nonnegative value to every such difference. The [geometric test](manuscript.md) identifies when the proxy can also change a comparison, either by breaking a true tie or by erasing a genuine improvement.

For nonconstant analytic returns on a connected open parameter domain, exact safety forces the same ordering, ties included. Smoothness alone leaves room for plateaus. If the policy family has compact occupancies spanning at least two directions, every positive tolerance permits a nonconstant proxy with a different ordering.

**How much does safety cost?** Now give the learner the full occupancy polytope, a reference policy and a bound on the angle between the proxy and hidden reward. Require the new policy to match or beat the reference under every allowed reward. A second-order cone program computes the smallest possible worst-case regret.

With three actions, suppose two look equally good and the reference looks worse. A fair mixture of the two is safe for angles up to and including \(90^\circ\). Just beyond that, only the reference remains safe. In the normalized example with unit reward length, optimal regret jumps from \(1/\sqrt2\) to \(\sqrt2\). A single deterministic proxy maximizer can already be a true worst action at \(60^\circ\).

[Exact assumptions](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)

Human technical review is pending. Priority is unestablished.

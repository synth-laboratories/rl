# A shortcut that costs almost the same

A traveller can cross two bridges, each costing $1/4$, or take a ferry charging one unit with probability $1/2+u$. Only a traveller who takes the ferry sees its charge. The ferry costs $1/4+u$ more than the most expensive bridge. Yet the difference in **trip** costs is only $u$.

Suppose the ferry owner drops the probability to $1/2-u$. The preferred route reverses. Any rule that performs well across arbitrary sequences of charges has to sample the ferry often enough to detect that difference. In the original world the leading logarithmic regret price then grows at least as $1/u$. Charging the rule just $1/(1/4+u)$ cannot work, even with unlimited computation.

## Which routes cause this problem?

Remove any itinerary containing every leg of a shorter feasible itinerary. If all remaining itineraries have equal length, the source arm gaps, when positive, are compatible with adversarial robustness at the level of the leading coefficient. An existing regularized method suffices. If two remaining lengths differ, the manuscript constructs a version of the ferry example. This answers the displayed question negatively and leaves the choice of algorithm for a corrected price open.

## What a learner can still do

* **When the order is trusted**, assume each leg outside the best route has greater mean cost than every leg on it. A proposed stochastic learner keeps a cost interval for each leg. It builds a short list of candidate routes by trying each possible lower threshold, then uses a linear program to choose among them. A single distribution guards against every possible best route consistent with the assumption. This gives logarithmic regret even when the best route is long.
* **When protection against arbitrary charges matters**, the proposed FTPL rule works for routes built from successive independent choices among disjoint bundles of legs. It draws a random perturbation for each bundle, scaling it by length. The model allows dependence among observed costs. The guarantee pays the actual bundle gap and allows a time-independent extra term.

The [formal scope](review/scope.md) describes the two-route obstruction and the stochastic decision checked in Lean. The full regret analyses are in the manuscript. Human review and priority are pending.

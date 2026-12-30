# FRL-641 · The price of finding the right direction

Imagine a controller with a perfect set of motors. Every motor works equally well. The controller has to discover which way each one points, and the uncontrolled state quadruples at every step. A controller that already knows the orientation would stabilize the plant and get excellent information from routine operation.

**How much can it cost to get started?** With $d$ motors, a noisy measurement of every state coordinate and an unknown orthogonal input matrix, the proposed minimax expected regret is
$$
 16^d+d^2\log(1+T/d)
$$
up to constants for large $d$ and $T\ge d$. The exponential term comes from the last direction the controller has yet to probe. A matching strategy makes large initial probes, cancels their effect without knowing the input matrix and gradually feeds back on the directions it has learned. It needs polynomially many real arithmetic operations per step. It can use exponentially large inputs.

The result rules out a dimension-polynomial square-root guarantee **uniformly over horizons**. A system-dependent startup allowance changes the question.

**What if ordinary operation gives no local information in one direction?** The answer depends on how the signal returns as the parameter moves away from the singular point. In a three-state family the manuscript gives matching upper and lower bounds for each allowed convex response curve. A learner makes one initial probe and tests the evidence before accepting a fitted gain. Examples give every positive power through one half, powers of a logarithm and a single fixed family with two different limiting slopes on a log-log plot of regret against horizon.

A final example has just one motor. Its gain can be arbitrarily close to zero. The family omits an uncontrollable limit, and the steady-state comparator is essential. The manuscript calculates the first correction to exponential growth in the horizon in this setting.

These are proposed results for specified families. The [formal scope](review/scope.md) distinguishes the checked mathematical steps from the complete statistical arguments. Priority is unestablished and human review is pending.

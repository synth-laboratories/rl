# FRL-643 · What can go wrong with two easy modes?

Suppose the state doubles each round. A motor can immediately bring it back to zero, up to fresh noise. The catch is that sometimes the motor runs backwards. The controller sees the state before acting and never sees the direction label. Its competitor knows the direction of the motor at each step.

**How often must the direction change to make regret linear?** The manuscript proposes an answer of about $\log_9 T$ changes over $T$ steps. The entire schedule can be fixed before seeing any noise or action. Even if the learner knows both possible models, it must act before finding out which one is in force.

The mechanism is visible in a single decision. With state $x$ and command $u$, the two possible means are $2x+u$ and $2x-u$. They add to $4x$. Expanding this identity until the allowed changes run out finds a branch with a large state. A late first change can create an especially costly starting point for the remaining branches.

The paper gives matching rates in this scalar problem for every fixed positive state multiplier. The behavior changes at one. There a randomized controller can track a bounded auxiliary trajectory while keeping the difference between its intended and actual motion centered. For a contracting system, detecting changes is enough.

**A separate obstacle comes from planning.** In a bilinear plant an action can multiply a state coordinate. The manuscript constructs a noisy system on a graph in which the first command selects the means of a set of Gaussian variables. The second command sees the realized variables and can react optimally. Even after accounting for that advantage, choosing good means encodes a large graph cut. The result is a conditional computational lower bound under the bit model in Section 4. It holds even with the plant and a stabilizer supplied.

The two claims use different comparators. The [formal scope](review/scope.md) distinguishes the finite arguments checked in Lean from the full probability and complexity arguments. Human review is pending and priority is unestablished.

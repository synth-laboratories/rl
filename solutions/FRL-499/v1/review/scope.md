# What the two-room certificate establishes

The [archived question](../../../../questions/FRL-499/v1/) asks for a guarantee over all admissible instances and all maximizing policies. One admissible instance with a strict loss suffices to disprove it.

## Formal model

[Definitions](../lean/Solution.lean#L11-L71) use false for left and true for right. The two goal coordinates are zero and one. Each state maps to its own coordinate, so both goals occur. The action itself names the next state. This implements a deterministic transition independent of the command. A policy entry gives the probability of going left. Its complement gives the probability of going right, covering all randomized rules on these actions.

The [occupancy and replay laws](../lean/Solution.lean#L78-L154) use the scalar left probability at each time. The recursion conditions on the current room with a single fixed command. A uniform initial left probability for each command implements independent starts and commands. Multiplication by the independent geometric mass and summation give the joint probability of command, state and action. Division by the sum over the two commands gives the conditional weight. Every joint probability is positive.

The [value laws](../lean/Solution.lean#L159-L206) average the Gaussian kernel at each time and include the factor $1-\gamma$ in the clock mass. In the forced-action recursion, time zero pays at the current state. The next state is the chosen action, and subsequent actions use the original command. The objective averages the four initial state and command combinations with their original probabilities.

## Ten checks

The [targets](../lean/Solution.lean#L317-L391) use namespace FrontierRL.Hindsight499.Certificate.

| Check | Mathematical content |
| --- | --- |
| checkedInstance | Discount, coordinates, valid policies and full action support of the collector |
| checkedGeometric | The independent clock sums to one and the weighted left probabilities sum to the occupancy formula |
| checkedReplay | The replay series has the claimed positive joint masses and normalized posterior |
| checkedReturn | The discounted kernel sum equals the value for every valid row policy in this model |
| checkedAction | The same correspondence after forcing the initial action |
| checkedPreference | Strict score margins at both states for both goals and all positive bandwidths |
| checkedUnique | The greedy support condition is equivalent to the specified switching and staying policy |
| checkedControl | Using the same command weights on both actions strictly favors the desired room |
| checkedScores | Exact objectives for the collector, greedy policy and direct move to the goal |
| checkedCounterexample | A greedy policy exists and every greedy policy incurs the stated positive loss |

[The ranking proof](../lean/Solution.lean#L211-L270) compares the posterior averages under the two candidate actions. [The control calculation](../lean/Solution.lean#L277-L311) covers every common convex weight at each state and goal.

The proof uses finite probability recursions and convergent real series. The translation from the process in the question to these recursions is explained above. Lean does not construct a separate path-space probability measure. The perturbation observation and the variable-parameter and worst-case results in the [written analysis](../manuscript.md) lie outside the certificate. Peer review and research priority remain unsettled.

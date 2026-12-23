# What the proof establishes · FRL-567

The algorithm applies to known curves $x^{a_i}$ with $0<a_i<1$, positive means and observations labeled by task. Constants may depend on the actual minimum mean even though the algorithm does not know it. The matching lower bound concerns a family with two tasks. It does not prescribe a lower bound at every fixed parameter.

## Checked argument

Lean proves a tangent bound for the power functions, controls the allocation error using a common marginal price and bounds the optimal shares from below under the stated first-order conditions. The moment calculation uses bounded masked observations, the specified means and vanishing cross terms for centered variables at different times. There is no cross-task independence condition in the squared-error sum.

The block certificate uses two functions on the incoming histories. The first is the previous squared error. The second is the conditional mean squared error of the fresh estimate. Lean combines the floor and interior bounds, charges the next block and sums arbitrary finite prefixes including a truncated final block.

For the lower bound, the checked steps include separation of the two-task optimal shares, the average of the posterior variance formula, the loss comparison given the pairwise posterior moment, and the harmonic sum.

## Written argument

Existence, measurability and the first-order equations for the optimizer are justified in the manuscript. So are the passage from the censored observations to the conditional moment assumptions and the construction of the block certificates on the history space. In the lower bound, the beta posterior, simulation of a censored learner and reduction from prior average to worst case are written. The formal statements take the corresponding moments as inputs.

The main [Lean declaration](../lean/Solution.lean) is `FrontierRL.Censor567.logarithmic`. The [verification record](verification.json) covers 31 target declarations. Human mathematical review remains pending.

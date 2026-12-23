# What the proof establishes · FRL-070

The reference and model pair can depend on the regularization parameter. One instance at each parameter works simultaneously for every admissible rule for breaking likelihood ties. The title asks whether exponential cost is necessary. The formal inequality asks whether a subexponential multiplier suffices.

The main [Lean declaration](../lean/Solution.lean) is `FrontierRL.Greedy070.every_rule`. The verification record covers 11 target declarations. The correspondence between the formal definitions and the original model remains open to human review.

- The headline asks if exponential dependence is necessary. The inner question asks if subexponential dependence suffices. The respective answers are yes and no.
- The three-action instance uses exactly two known models, one true, a constant context and positive probabilities for every action and label. The proof covers all ways of breaking likelihood ties, including a randomized choice after observing the first label. It assumes exact maximum likelihood. The likelihood differences can be smaller than machine precision.
- The event starts with a self-comparison at the reference and a win by $A$ over $O$. Subsequent likelihoods strictly favor the decoy. The exponent $T-2$ applies only after these two draws. Either equilibrium puts at least half its mass on $A$ at the second draw.
- Pure $B$ is a feasible deviation of the minimizing player. It need not itself optimize the regularized game. Counting its entropy penalty with a positive sign in the gap would be an error. The proof subtracts it. In the decoy equilibrium calculation each player optimizes the same one-player objective, by separability.
- Lean checks the numerical class bounds, horizon, decoy optimum, the true self-best-response odds and resulting mass bound, the strict likelihood inequalities on all allowed continuations, the conditional event product, the arbitrary discrepancy width sum, the payoff of the pure deviation and the multiplier inequality. The minimax interpretation, identification of the conditional product with the specified event in the algorithm, and reduction of the width supremum are written. So are the upper comparison and the singleton endpoint.
- The first-round normalization defect persists even in a known model. It does not explain the main lower bound. The latter discards round one and works at $\delta=1/4$.
- Changing the second sampler can invalidate the prefix probability bound because $B$ then need not be rare.

The strict_necessary declaration converts the payoff and complexity estimates into the necessary multiplier. The link to the actual comparison process is given in the manuscript.

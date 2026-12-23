# What the finite-record proof covers

The theorem `FrontierRL.Cycles.fixed_record_mse` evaluates the ratio estimator on a finite law of independent cycles after a random delay. Its assumptions include positive lengths, bounded rewards, identities for centered totals, second moments and residual waiting-time bounds. It proves the $2^{19}$ bound with the empirical mean, the random number of completed cycles, and the zero-output case. The extra cycle is part of the proof alone.

The manuscript derives the assumptions for an arbitrary finite irreducible aperiodic chain. It identifies the stationary target by the Poisson equation and proves the moment bounds for returns. To connect this countably supported distribution to the formal finite experiment the final section compresses all lengths exceeding the record. No compressed cycle can enter the estimator.

For the lower bound `two_records` compares two product laws of flip indicators. It bounds the **sum** of the two risks below by $h^2\min(1,h/n)/27$, yielding $1/54$ for the maximum. The paper identifies the chain records with these lists, computes their targets and averages over any common random seed. The formal result does not presuppose that the learner uses a cycle estimator.

[Lean source](../lean/Solution.lean) · [Verification record](verification.json) · [Proof](../manuscript.md)

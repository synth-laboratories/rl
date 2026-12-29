# A deterministic bound for every set of observed episodes

The featured proposition is `MovingStarts.width_budget_stmt`. It concerns the width argument in [§§3–4](../manuscript.md). Its inputs are finite real arrays indexed by assigned episodes, with a final layer of terminal entries. They describe the inequalities left by the updates. They do not specify a probability law for the episodes.

## What the theorem needs

At each nonterminal layer the chosen upper score equals the upper state maximum and the chosen lower score is at most the lower state maximum. The two scores respectively lie below and above the previous-stage averages of the corresponding next-state maxima, allowing a nonnegative radius on either side. The same matrix transports both arrays. Its entries are nonnegative, each row sum is at most one and each column sum is at most $1+1/H$. A first-stage row may have zero mass and unit radius. Each layer's summed squared radii are at most $K$. At the terminal layer the scores agree, as do the state estimates.

The finite stage construction gives the matrix condition when all users of a given visit average equally sized sets containing it and the number of those users is at most the allowed multiple of that size. It permits a truncated next stage. The two-to-three example attains the squared norm ratio $3/2$. An abstract two-layer example has total squared width 10 and total gap 5 with zero calibration error.

## What follows

The chosen action width is the positive part of the difference between its scores. The proof bounds the total of its squares by
$$
 4H^2\exp(2)(1+H)K .
$$
This first conclusion has **no hypothesis about true action values**. It uses weighted Cauchy, a column count and a finite backward recursion.

For the second conclusion take any common error parameter $W$ for which the true optimal value is at most the chosen upper score plus $4W$ and the lower score is at most the chosen action value plus $2W$. These comparisons are inputs. On every set of episodes $I$, the squared positive part of the sum of observed gaps less $6WH|I|$ is at most $H|I|$ times the energy bound. This conclusion is about rows actually visited. The conditional estimate in (10) uses a separate concentration step.

## Other finite calculations

The reference calculation bounds how far an unfrozen reference can move when its state width exceeds $1/H$ and the drift is at most $1/H$. The two-block calculation treats old and recent visit distributions, a common reference kernel, row drift in $\ell_1$ and pointwise nonincreasing references. With a bound on the motion to the final reference it controls the centered split expectation from both sides. The local charge is $6w$ plus the weighted reference motion, with $w$ the drift at that layer. This is the conditional algebra of (9), (15) and (16). The empirical radii are treated in prose.

Other statements include the scalar normalization of a stopping step, the loss of an incorrect rare-transition action given the continuation gap, and deterministic inequalities for aggregating missed-test costs. The example arrays illustrate the finite hypotheses. They need not be complete trajectories of any particular MDP.

## Remaining arguments

The construction of the arrays from stochastic trajectories, the bound on radius energy, concentration on visited rows, coupling of hypothetical tests, random restart count, expected regret, testing lower bound and asymptotic comparisons are manuscript arguments. Lean does not assert the full algorithmic theorem or its optimality. Human review and priority remain pending.

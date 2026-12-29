# What the formal argument compares

The featured proposition is `InputPrice.information_price_stmt`. It proves a finite version of (16) in the [manuscript](../manuscript.md). It does not assume a total variation bound or a positive lower bound on observation probabilities.

## Two finite experiments

The two laws start with the same distribution. Each has a sequence of transition kernels on the same finite set, which may encode the full history. Entries are nonnegative square roots of probabilities. At every update the squares of the new state entries are sums of incoming edge masses. Every kernel row has squared norm one, including rows at unreachable states. The proof allows distinct histories to merge. Cauchy's inequality on each destination implies that merging can only increase affinity. Summing losses of affinity gives a bound on total variation squared by twice the sum of the conditional deficits averaged under both laws.

For the control comparison the inputs also include a common array of signed changes $J$, nonnegative excursions $h\le U$, nonnegative mean movement fees and an interval array. The sum of each column of this last array is at most $d$. The mean $|J|$ at a row is at most that row's weighted sum of the fees. Each $|J|$ is at most two. Finally the deficit of that row's two conditional laws, at every state, is assumed at most
$$
 320 e^2 d^2 J^2 + \min\{1,320(eh)^2\}.
$$
Here $d,e,U\ge0$ and $1\le p\le2$. The theorem bounds the squared distance of the final laws by
$$
 1280\big(e^2 d^3 + \min\{e^p,e^2 U^{2-p}\}\big)
 \left(\text{sum of fees}+\text{sum of mean }h^p\right).
$$
The formal proof includes the power comparison for unrestricted excursions as a separate lemma. A two-step, two-state example realizes the finite assumptions with unit charge and strictly positive final distance. It is a probability example. It need not be a plant trajectory.

The finite regret consequence uses a common bounded statistic of the terminal state, two expected cost comparisons, a lower bound on their mean fee, and two smallness inequalities on the signal. The intended statistic is the sum of the first $T-1$ clipped controls. Separate inequalities cover the delayed hinge, clipping, the polynomial for overlapping innovation densities after integration, and the sign of the sum on a low-regret path. The formal proof does not derive the conditional density bound from the original plant.

## Reconstruction from noisy coefficients

`InputPrice.reconstruct` deals with scalar sequences and two length-$n$ lag filters of absolute coefficient sum at most $1/2$. From time $n$ onward the true signal obeys the first recurrence and the prediction obeys the second. The first $2n$ data points have absolute error at most $r\ge0$. The prediction starts with the first $n$ data points. On the next $n$ data points the fitted residual is at most $3r/2$. For every finite prefix the sum of absolute prediction errors is at most $14nr$. The proof includes commutation of delayed filters, propagation of the residual and the separate effect of the fitted filter. Existence of the first recurrence after decimation and choice of the second by linear programming are in prose.

## Remaining arguments

The actual disturbances have continuous densities. The integrations, analysis of the parent map, coupling to the stopped test, and selection of deterministic hard instances are manuscript arguments. So are the reduction from stabilizing controllers, matrix projection, exploration and online control analysis, the unrestricted comparator example and the asymptotic rates. The proof file does not assert a complete formal minimax theorem. Human review and priority remain pending.

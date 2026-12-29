# What the formal result covers

## One decision with two saved policies

The named theorem is `SafePrices.episode_guarantee`. The parameters describe an optimum $V$, a price ceiling $M$, reward and cost estimates and a current price interval. A point contains its true excess $D$, its reward and its quoted upper excess $u$. The formal book invariant requires $0\le l\le h\le M$, a saved negative quote at $h$, and either a positive quote at $l$ or an absent left endpoint at zero. Each saved point has $D\le u$ and reward at least $V+zu$ at its own price $z$.

For the proposal, the hypotheses require $U$ to dominate $V$ and the proposal’s scalar value at the midpoint. The upper excess and lower reward estimates are conservative, each within $2w$ of its true value. Assume $|u|\le H$, $\epsilon\ge0$ and either width at most $\epsilon$ or failure of the retention test (6). In the paper $\epsilon=1/K$.

The rule chooses a partner from the signs, or uses the proposal alone. Its output has training probability $\alpha\in(0,1]$, nonpositive true excess and reward gap at most
$$
 \alpha\bigl(3G+6(1+M)w\bigr)+\epsilon H/2,\qquad
 G=U-F_\lambda(q).
$$
The probability and both values are computed from the inputs. Feasibility of the output and the reward inequality are conclusions. Separate results prove initialization, the price adjustments on both sides, the factor $3/4$ contraction, and the zero-quote stopping case.

In the one-step example the baseline pays and earns zero. For a budget of $1/2$ the second action costs and earns $3/4$. The source checks the optimum, a failed test with training probability $2/3$ and an exact cost match, and successful retention with a more accurate reward estimate. The proposal taken alone violates the constraint.

## Other finite arguments

* The margin and price inequalities require valid confidence bounds. The computable scalar upper bound uses the prefix regret inequality and the sample-mean error as assumptions. A finite binary tree gives exact first and second moments of the difference between assigned and received charges under adaptive selection. The finite sum theorem uses a bound on the realized selection error.
* The stage calculation includes a partially filled stage, weighted propagation over layers, and transfer from selected visits to ideal sums assuming two deviation bounds. The empirical-variance calculation centers finite samples, controls the change in their standard deviations and proves the two-sided update estimate given (15). No independence of the paired target samples is assumed there.
* For state-and-time deployment the finite arrays record state and label. The source covers proportional splitting, zero-mass rows, absolute-error contraction, refresh and rollout recurrences with given one-step errors, and scalar reserve and weight calculations. The statistical guarantees for estimating tables, the organization of sweeps and their total cost are in prose.
* The lower-bound checks include the binary divergence inequality, averaging the testing bounds, the probability conversion, the terminal costs and the inverse-margin payment. The full law of the interactive experiment, the information chain rule and conversion to a testing inequality are in prose.
* For several budgets the finite results verify normalization, feasibility and the charge from compensating weights under the stated inequalities. Existence of those weights, the linear programs and ellipsoid argument are in prose.

## Claims outside Lean

The file does not construct a probability space for adaptive interaction or formalize the entire algorithms. It does not derive the concentration events, their simultaneous probabilities, the regret rates (1), (14), (17), the minimax lower bound (2) or the resource bounds end to end. These are manuscript claims.

The guarantees concern each randomized policy’s value given the past before its private draws. Conditioning on the realized policy label, bounding each trajectory’s cost or imposing instantaneous safety changes the problem. The direct lottery remembers one bit. The separate construction with a Markov baseline and fresh randomization has a larger polynomial factor. The storage count uses real scalar words. Priority and human review remain pending.

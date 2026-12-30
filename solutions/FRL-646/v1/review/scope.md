# Formal scope

## A decision before the next observation

`SuccessPricing.exact_slot` establishes the one-slot inequality in §2, including the choice of one decision that works for every feasible allocation and every vector of service probabilities. It concerns finitely many edges and finitely many linear capacity inequalities. The unknown coordinates range over real intervals.

* A `Network` fixes one coefficient row per constraint and one set of prices per edge. A `Test` consists of feasible use probabilities and arbitrary service probabilities, all in $[0,1]$. A move gives an activation probability and two update values per edge. `permitted` checks the same capacity rows on the activation vector.
* On each edge $w\ge0$, $d\ge1$, $u,\beta,a>0$, $a^2=du$, $1/2\le b\le B$ and $\beta a d\le Bu$. The function `movement` computes the expected change, including the possibility of no attempt. The fixed square-root term cancels from the change. The function `fee` subtracts $u/(4d)$ as well as the quadratic charge. With the same parameters on the $d$ edges of a row, the first subtraction totals $u/4$, as in (6).
* The conclusion supplies a permitted move for which the sum of fees is nonpositive for **all** tests. The tests come after the move in the quantifiers. The supplies of service in the formula are $x_e\mu_e$.

## How the proof removes the prior

`success_moment` and `short_square` check the second moment and the information bound (4), using zero for posterior means on null outcomes. `price_edge` and `bayes_response` combine the update, its clipping loss and common feasibility under any finite prior.

The formal proof takes a different route through the minimax step. For a finite list, `uniform_slot` uses squared positive cumulative fees to find a uniform mixture within any positive tolerance. `pool_jensen` averages the updates with weights proportional to activation. This lets `finite_slot` replace the mixture by a single move. A compact domain and the finite intersection property then remove both restrictions, including the tolerance.

`numerical` gives the exercise's conditional means. In a two-edge, one-server example `example_response` proves feasibility at tolerance $1/10$. Theorem `update_required` shows that leaving all update values at their initial settings throughout the mixture cannot meet that tolerance.

## What still requires the manuscript?

The checked result is a statement about marginals and algebraic expectations. Implementing marginals as schedules, the conic computation, the stochastic queue process, the prefix estimates, all network rates, the one-server theorem and the approximation of the fixed-graph game rely on the manuscript. Human review and priority remain pending.

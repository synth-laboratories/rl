# Scope of the grouped portfolio comparison

The formal source checks components of both theorems. Its featured statement is `Grouped.portfolio_bound_stmt`. All theorem names below are in `Grouped`. The paper supplies the algorithm and proves how its trajectories lead to the hypotheses of the formal comparison. The source does not execute that algorithm.

## What the featured theorem takes as input

For each row the witness lists deviations from one at its resets, the final deviation and a positive ratio at a comparator. These histories are mathematical witnesses and do not contribute to the operational storage count. The scalar tracking condition `close` bounds the first change by $1/128$ and multiplies that bound by six after each reset. Equation (6) implies this relaxation since $2\sqrt E=1/128$ and $\sqrt{2/\theta}<6$.

A run starts at zero objective gap. It records insertions, merges, batches and single volume changes through inequalities on the old and new minimum and gap. The source uses a potential equal to the minimum minus sixteen times the gap. For instance, on insertion the new gap must be at most $J/32$, which follows from the much stronger relative contraction and provisional estimates in §§4–5. A batch needs a new gap at most $g/16$ and a minimum loss of at most $15g$. The volume debit is counted once per queued update. The terminal inequalities require the total movement energy to cover the count times $E$ and the final minimum to be at most the sum of comparator tangents plus a budget.

For every such run and every family of row witnesses, `portfolio_bound` bounds the sum of log comparator ratios by the budget minus the starting minimum. This includes the scalar and bookkeeping arguments. It assumes the link to the actual matrices, the accumulation of triggering energies and the bound at the comparator. The paper establishes those links and the order of the budget.

## Which steps are checked?

| Part | Formal content |
| --- | --- |
| Quadratic rows | `row_identity` and `tangent_contact` compute the quadratic remainder after an arbitrary list of discounts. `mean_square`, `energy_control` and `drift` give the moment and change bounds. |
| Logarithmic slack | `log_window` proves the needed estimate on the narrower upper range $u\le1/8$ including the small arguments used here. `log_support`, `slope_bound`, `line_credit`, `bank` and `row_budget` cover the true log loss, terminal slope and the energy debit. |
| Changes in the minimum | `change`, `telescope`, `minimum_floor` and `portfolio_sum` supply the run and row reductions. `price_cap` treats any objective under the log shift. `simultaneous_square` and `batch_floor` allow arbitrarily many coordinates to change together. `cost_strict` checks the numerical price inequality. |
| Groups and insertion | `ceiling_count` finds two small traces from the total trace bound. `at_play` bounds the sum of squared normalized payoffs. `young_signal`, `log_price`, `joint_gain` and `tiny_signal` cover scalar estimates of §5 given the inverse-form and displacement comparisons. |
| Log weights | `trace_distance` separates the perturbed multiples from integers. `count_variance` and `cut_lower` give the variance bound for finite integer counts with a bracketed mean. `fixed_ball` converts a two-regime growth bound to a squared-distance estimate. |
| Layers | `layer_covariance` proves the sign of a Laplacian pairing for two consistently ordered vectors. `layer_square`, `layer_growth` and `spectral_split` check the summation and two cases used for (10). |
| Arithmetic updates | `multiplier_error` and `scaled_point` bound the log error and range of the power update. `clipped_error` transfers a one-sided error to an optimum clipped by the approximate bound. `projection_scalar` and `projection_array` check the inequality for clipped coordinates. |
| Complexity estimates | `accelerated_step` combines smoothness, convexity, derivative error and projection inequalities into a single energy step. `phase_prefix`, `phase_contraction` and `geometric_phases` propagate scalar error bounds. `prefix_resets` combines the squared travel requirement with the counter bound and an exponential comparison. |

The prose establishes convexity and the determinant identities, the eigenvalue and cut estimates, all local metric and domain arguments, the projected iteration's hypotheses, the log series accuracy, the loop and queue invariants and the resource count. In particular, computing a trace, forming the comparison budget, establishing that all resets were charged and smoothing the comparator are outside the formal theorem. The small examples and tests in the research process are not formal evidence for those steps.

The worst-case number of doublings in §9.2 is uniform. That loop may exit early. At gap zero the offset estimate is a weak inequality with both sides zero. Human review and priority remain pending.

# Formal scope

## From the sampling rule to regret

The main result in the Lean file is `DirectSampling.separation`. It covers a finite version of the lower bound in §3. The two actions are the coordinate vectors, with means $1/2$ and zero. The horizon is an integer $n\ge2^{20}$. Write $H=\sqrt{n\log n}$. A tape specifies the two sequences of average noise values at each prefix length. The ridge estimates, the confidence radius in (1), the separate scores (2) for $0\le\rho\le1$ and both log information gains enter the objective.

* On each fixed tape the policy gives the probability of taking the worse arm at a given time and count. It must minimize the ratio when $n/2\le t\le n$ and the worse arm has been played fewer than $H/2048$ times. Elsewhere it can use any probability. These conditions use real arguments, so an extension off the integer grid is required. Only integer arguments occur in the recursion. `rule_exists` proves existence for arbitrary estimates.
* On a balanced tape the absolute values of all nonnegative-prefix averages are at most three. The values at zero and off the positive integer grid may be set to zero. `scarce_play` excludes every minimizer with probability below $H/(20n)$ in the indicated region using an estimate difference of at most seven. `conditioned` then bounds the chance of missing the count target by $\exp(-H/320)$ via the exact two-branch recursion. `tapes_exist` gives a balanced tape and an admissible rule, with a strictly positive probability of choosing the worse arm at the final time if its count is still zero.
* For any finite distribution on tapes, assume the mass outside the balanced set is at most $b=4/(\exp(9/2)-1)$. Then `separation` gives probability at least $1-b-\exp(-H/320)$ of reaching the target. `regret_lower` bounds expected pseudo-regret below by $H/8192$. `no_log_bound` shows this exceeds any fixed multiple of $\log n$ at arbitrarily large horizons.

For §10, `raw_forces` and `clipped_forces` check the scalar decision once the stated uncertainty, estimate and information inequalities hold. `both_below` exhibits unequal positive scores that both fall below the cap.

## What still requires the manuscript?

The Gaussian concentration bound yielding the budget, integration over continuously distributed streams and treatment of arbitrary history-dependent tie breaking are outside these checks. So are the unbounded-action example, the higher-rank and asymptotic results, the inverse-trace argument and the logarithmic upper bound, the orthogonal allocations and the derivation of the common-offset estimates. Human review and priority remain pending.

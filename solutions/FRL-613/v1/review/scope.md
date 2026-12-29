# What the formal comparison establishes

All names are in `TailProfile`. The headline result is `adaptive_frontier`. The file also checks several components of the upper bound.

## Actions, histories and changes of law

`Policy` stores an arbitrary state, a distribution over a finite set of arms for every state and a state update given the chosen arm and observed reward. A history can itself serve as the state. The recursion `run` evaluates a statistic of a pull count on deterministic rewards. `histogram_test`, `count_moments`, `count_step` and `total_pulls` recover the count distribution, its averages and the total horizon. The two possible next states in `loss` allow the policy to react to a replacement reward.

`bandit_coupling` proves a lower bound by keeping the paths on which that replacement is never seen. It allows all the other paths to evolve under the changed observations. The argument uses an induction on the horizon, including a survival probability when the chosen arm is the changed arm. The separate `coupling` comparison bounds the average of this expression below using the mean count. These arguments make no assumption of a predetermined pull schedule.

## Hypotheses on the claimed profile

There are $K=k+2$ arms, a natural horizon $N\ge K$ and a set $B$ of moment roots containing one. In this paragraph $B$ denotes the **set**, corresponding to the interval ending at the manuscript's cap. The real function $F$ has one value per order parameter. The hypothesis `covers` asks it to upper bound the following actual expected costs for each $e$ in $(0,1]$.

* On a zero baseline with one arm paying one with probability $z$, the cost per pull of any other arm is $z$. This tests the unit scale.
* On a deterministic first arm of reward $a>0$ against zeros, the cost is $a$ times the sum of expected pulls of the other arms. It is compared with $F(e)\max(1,a)$.
* On a competing arm paying $2a/z$ with probability $z$, the allowed moment root $U$ must satisfy $1\le U$, $a\le U$ and $z(2a/z)^{1+e}\le U^{1+e}$. Costs are the gaps to $2a$ as in `gain_identity`. The corresponding bound is $UF(e)$.

These are sufficient tests on a subclass. In the application every root between one and a scored $U$ is scored, so the deterministic comparison at $\max(1,a)$ is available. No lower bound on $F$ is assumed. `nonempty_cover` verifies the tests for $F(e)=2N$ for every policy and set. The conversion from the manuscript's worst-case supremum over general laws to these finite test families is in prose.

## The comparison

For each deterministic baseline, the proof of `count_extraction` uses a competitor whose expected pull count is at most the average over competitors. `spike_feasible` checks both moment regimes. `profile_lower` and `adaptive_frontier` produce a single $1\le m\le N/K$ such that
\[
  K m+N\min\{m^{-e/(1+e)},(U/m)^e\}\le1040F(e)
\]
for every tested order and every $U\ge1$ in the set. This covers the lower comparison at an arbitrary finite cap and simultaneously at all finite roots for the unbounded set. Passing to suprema and interpreting the exponents uses the paper argument. The formal claim does not require a probability space for arbitrary reward distributions or a reduction of all possible random seeds to a state representation.

## Upper bound and limits

`batch_regret` is deterministic. Given nonnegative gaps and batch lengths, a time budget and the selected-index comparisons, it bounds the regret by the reference error, a charge of $40m$ per arm and explicit large-error terms. `variance_tail` and `dyadic_tail` cover scalar estimates for summing those terms. `removal` converts a moment tail inequality into a bound on the loss of a failed comparison. `test_charge`, `order_separation` and `anytime_power` check inequalities in the refinement and the corollaries.

The median estimates, simultaneous control over sample sizes, tournament, full adaptive index analysis, the fixed-instance upper and lower rates, the short horizon and the epoch construction rely on the manuscript. No empirical test substitutes for a proof of those statements. Human review is pending.

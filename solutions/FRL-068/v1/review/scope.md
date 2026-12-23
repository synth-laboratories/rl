# Pathwise estimation lower bounds

**Formal comparison.** For each pair of chains, both laws use the same reward function at every state. Any estimator on a record containing states and observed rewards gives a function of that state path. The Lean statements quantify over every starting state and every such real-valued path function. Extra randomization cannot improve absolute loss after taking the estimator's conditional mean given the record.

* `lower_two` treats $0<a<1$ on two states and includes the factor that vanishes as deterministic alternation is approached.
* `lower_three_or_more` gives the rate lower bound for $aS\le1/8$ on $S\ge3$ states, including the pair of kernels with the same Poisson solution.
* `lower_entire_range` gives the nonreversible lower bound through $a=1/(S-1)$ for $S\ge3$, with exactly $S$ states.
* `target_limit` identifies the stationary limiting variance from the finite-kernel hypotheses. The formal testing argument uses a path overlap bound. The manuscript uses a relative-entropy estimate and Pinsker's inequality.

**Written arguments.** The manuscript derives the equivalence for starts away from stationarity, converts risk to sample bounds, proves the upper bounds and gives a further lower bound for reversible chains with adjustable slack. The Lean certificate covers the named lower bounds and stationary identity. It does not supply the upper bounds. We do not claim uniform matching constants near the feasibility boundary in growing dimension.

[Lean source](../lean/Solution.lean) · [Verification record](verification.json) · [Proof](../manuscript.md)

# FRL-314 · Two batches improve the Bernoulli error exponent

## One update suffices

Yes. For every fixed \(K\ge3\), a single two-batch rule has a strictly larger fixed-budget error exponent than equal allocation on every interior Bernoulli instance with a unique best arm. The rule takes \(n=\lfloor T/(2K)\rfloor\) pilot pulls per arm, finds the lowest pilot count and sets \(s=\lfloor W/[4(K-1)]\rfloor\), where \(W\) is the second-largest count with multiplicity. It brings the lowest-count arm to \(2n-(K-1)s\) pulls and each other arm to \(2n+s\). Every arm remains eligible for the final empirical comparison. Leftover pulls are ignored and budgets with \(n=0\) use equal allocation. [Manuscript §§1–3](manuscript.md#1-results) · [Wang, Ariu and Proutiere, open problem 1](https://raw.githubusercontent.com/mlresearch/v235/main/assets/wang24c/wang24c.pdf#page=2)

On \([\delta,1-\delta]^K\), the guarantee is at least \(1+\delta/[8(K-1)]\) times the equal allocation exponent, even with arbitrarily small positive gaps. This is the sharp uniform coefficient for the manuscript's bound. The claim concerns the lower-limit exponent as \(T\) grows. At an individual finite budget equal allocation can have lower error. [Compact bound](manuscript.md#34-a-sharp-guarantee-from-the-certificate-on-a-compact-interval) · [Worked example](exercise.md)

## How much adaptation is needed

One nonadaptive batch cannot weakly improve every Bernoulli exponent and strictly improve any, even with a randomized allocation and an arbitrary recommendation. A sequence that improves strictly everywhere fits a cap of \(M_T\) possible terminal count vectors exactly when \(M_T\to\infty\). A fixed finite menu can still match or improve every exponent and improve some strictly. [Manuscript §5](manuscript.md#5-how-much-adaptation-is-necessary)

## Two benchmarks

Across the full open Bernoulli parameter space, the best worst-instance factor over equal allocation is \(1\). Against the stronger static oracle that chooses its proportions using the true means, the best worst-instance fraction is \(1/K\). Both comparisons take the budget limit at each instance before taking the worst case. The manuscript also gives the price \(K\) in four named unbounded exponential families and a condition that characterizes admissibility of equal allocation in a common regular one-parameter family when \(K\ge3\). [Static price](manuscript.md#4-the-exact-static-oracle-price-in-the-linear-regime) · [Family criterion](manuscript.md#6-which-exponential-families-admit-an-improvement)

The [verification scope](review/scope.md) maps 154 Lean declarations to the Bernoulli proof and states the scope of the other manuscript results. The [literature review](review/literature.md) compares the closest allocation and lower-bound results. Human technical review is pending. Priority remains unestablished.

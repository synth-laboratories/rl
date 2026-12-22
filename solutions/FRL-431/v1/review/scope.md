# A counterexample to Option 2’s instance-dependent rate

The [archived question](../../../../questions/FRL-431/v1/) specifies a power-of-two number of arms and the Option 2 stage allocation. We refute the claimed instance-dependent inequality even when rewards are bounded in $[0,1]$, the best mean is unique and the decisive final comparison is strict on the event that certifies failure. The result concerns the 2023 benchmark introduced in [Theorem 1](https://proceedings.mlr.press/v202/zhao23g/zhao23g.pdf#page=4).

## What is sampled

The [reward law and empirical stage means](../lean/Solution.lean#L150-L175) give the best arm reward $1/2+X/4$, where each $X$ is a fresh fair sign, the second arm constant reward $1/2-1/n$, and every other arm zero reward. A finite product of sign vectors suffices for the entire run. The [finite probability model](../lean/Solution.lean#L611-L664) averages over all earlier sign vectors and independently over the final sign vector with equal weights. The other arms require no random values because their rewards are deterministic. This uniform finite average is the probability of the bandit experiment.

At each stage the [policy](../lean/Solution.lean#L383-L435) ranks the surviving arms by the mean of that stage's samples and retains the top half. At stage $\ell$ each survivor receives exactly

$$
m_\ell=\left\lfloor\frac{T}{81n}\left(\frac{16}{9}\right)^{\ell-1}\ell\right\rfloor
$$

new pulls. Stage sizes and this integer allocation depend only on the number of arms and the budget. The procedure uses arm labels for its fixed tie order. The means and the tolerance appear only in the analysis. Zhao et al. explicitly describe this fresh-stage convention in [Appendix D](https://proceedings.mlr.press/v202/zhao23g/zhao23g.pdf#page=47), where they also discuss reuse of earlier observations as a practical variant.

The construction applies with $d$ complete halvings, as intended by the source algorithm and specified in the archive. The floor in Option 2 ensures that total sampling is at most $T$. Cumulative estimates and reassignment of the unused budget concern separate variants.

## What the nine comparisons cover

- [Reward law](../lean/Solution.lean#L933-L943). The means have the required sorted order, each reward lies in $[0,1]$, and the centered exponential moment is at most $\exp(t^2/2)$ for every real $t$.
- [Instance complexity](../lean/Solution.lean#L945-L952). At $\varepsilon=1/(2n)$ both good-arm counts are one and the exact maximum of bad-arm rank divided by gap squared is $2n^2$. Thus $M(\varepsilon)=H_2(\varepsilon)=2n^2$.
- [Budget accounting](../lean/Solution.lean#L954-L961). Every stage count is positive under $T\ge81n$, and the sum of all pulls is at most the budget.
- [Ranking rule](../lean/Solution.lean#L963-L971). The retained set contains the floor of half the candidates, ordered by empirical reward with a fixed label order for ties. In a completed dyadic run every active set before halving has even cardinality.
- [Survival and final recommendation](../lean/Solution.lean#L973-L982). Both positive-mean arms survive every nonfinal stage for every reward realization. Exactly one arm survives all $d$ halvings.
- [Tail bound](../lean/Solution.lean#L984-L987). For a sum $S$ of $m\ge1$ independent fair signs and $256m\le n^2$, the strict event $nS<-4m$ has probability at least $3/32$.
- [Error of the actual procedure](../lean/Solution.lean#L989-L994). Under the final-stage sample condition, the candidate chosen by the recursive survivor rule is $\varepsilon$-bad with probability at least $3/32$.
- [Asymptotic separation](../lean/Solution.lean#L996-L1001). Along the family in the paper the last-stage sample condition eventually holds, the lower probability bound persists, and the hardness-normalized budget diverges even after division by any fixed power of $\log(2n)$.
- [Quantified negative answer](../lean/Solution.lean#L1003-L1023). For every $c,C>0$ and $q\ge0$ there is an admissible number of arms, tolerance and budget satisfying both archived lower budget conditions for which the proposed exponential upper bound is strictly violated.

The [end of the Lean file](../lean/Solution.lean#L1027-L1045) lists the nine type comparisons and their axiom queries.

## How far the answer goes

The counterexample varies $n$ and chooses $T=81n^2 2^k$ with $n=2^{12k}$. The failure probability is bounded below by an absolute constant despite the divergent hardness-normalized budget. It has one good arm at the chosen positive tolerance, which suffices to disprove the proposed uniform assertion across instances.

[The minimax theorem](https://proceedings.mlr.press/v202/zhao23g/zhao23g.pdf#page=30) has a different budget condition. Along our family $T\varepsilon^2/n=81\cdot 2^k/(4n)$ tends to zero, so the minimax high-probability guarantee remains consistent. The actual expected simple regret is at most $1/n$ because the only possible recommendation besides the best arm is the runner-up.

The Lean result concerns the Option 2 schedule and the stated uniform, positive-accuracy guarantee. For the separate allocation question, Sections 5–7 of the [manuscript](../manuscript.md) provide a written proof for powers of two. Its fresh samples combine two stage allocations in a single comparison. Its instance-dependent exponent permits a fourth power of the logarithm. Lean checks only the negative answer for Option 2. The related literature and the distinction between the 2022 and 2023 formulations are described in the [literature note](literature.md).

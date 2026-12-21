# How far should a traveler trust a forecast of road closures?

FRL-093 · Revision 1 · Conjecture · Posed 22 Sept 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-093.html)

Planning › Online navigation · Shortest path with predictions · Expected competitive ratio

A traveler has a map of possible routes and a forecast of which links are closed. How much extra distance must a randomized route planner allow for faulty forecasts if it promises a near-shortest trip when the forecast is right?

## Formulation

In a known finite undirected graph with nonnegative edge lengths, distinct simple s-to-t routes share only s and t. For an integer k ≥ 1, fix an actual closure set B and a predicted closure set P, each containing at most k edges, before the algorithm draws any randomness. At least one s-to-t route is open. The traveler starts at s knowing P, k and a positive parameter ε at most k. At each vertex, including s, it learns the true status of incident edges. Write L for total distance to t, counting backtracking, and OPT for the shortest open distance. Require expected distance at most (1 + ε) OPT on every input with P = B.

$$
\mathbb E[L]\le (k+k/\varepsilon)\,\mathrm{OPT}\qquad\text{for every }P\ne B
$$

For each k and ε, can one randomized planner also meet the formula on every input with an inaccurate forecast? The expectation is over its own random choices for each fixed input. The offline benchmark knows the actual closures from the start.

## What the evidence establishes

- **Bampis et al. · 22 Sept 2022** · [Theorem 3, p. 8](<https://arxiv.org/pdf/2209.11100v1#page=8>) — The worst-case ratio of any planner with the exact-forecast guarantee is at least k + k/ε. This lower bound already holds when the forecast gets at most two edge statuses wrong.
- **Bampis et al. · 22 Sept 2022** · [Theorem 4, p. 10](<https://arxiv.org/pdf/2209.11100v1#page=10>) — A randomized strategy keeps the exact-forecast guarantee and limits its distance for arbitrary forecasts to k + 4k/ε times the optimum.
- **Bampis et al. · 22 Sept 2022** · [Theorems 5 and 6, p. 12](<https://arxiv.org/pdf/2209.11100v1#page=12>) — The proposed bound is achieved when at most one edge can close and when all complete routes have equal costs.
- **Bergé et al. · 9 Oct 2026** · [Section 1, Main result, p. 3](<https://arxiv.org/pdf/2610.13712v1#page=3>) — On unit-weight solid grids with no forecast, the optimal deterministic ratio is of order √k. This guarantee uses the grid geometry and addresses the cost of routing without predictions.

The target concerns static closures learned locally on internally vertex-disjoint routes, with a potentially incorrect forecast supplied before departure.

## Source

Evripidis Bampis, Bruno Escoffier, Michalis Xefteris · [Canadian Traveller Problem with Predictions](<https://arxiv.org/pdf/2209.11100v1#page=12>) · arXiv 2209.11100v1 · Section 3.2, conjecture immediately before Theorem 5, p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-093) · [All questions](../../../README.md)

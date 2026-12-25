# Can simple stochastic games with k random vertices be solved deterministically in single-exponential 2^O(k) poly(n) time?

FRL-601 · Revision 1 · Open question · Adapted from the formulation of 11 Dec 2007 · [FrontierRL](https://frontierrltheory.com/questions/frl-601.html)

Planning › Simple stochastic games · Few random vertices · Parameterized runtime

Turn-based simple stochastic games with k random vertices can be solved in k! poly(n) deterministic time by ordering the values of random nodes. Can the factorial dependence on k be reduced to single-exponential 2^O(k) poly(n)?

## Formulation

Let G=(V_Max ⊔ V_Min ⊔ V_Rand ⊔ {sink_0, sink_1}, E) be a turn-based simple stochastic game on n vertices with |V_Rand|=k binary fair-coin random vertices, where Max tries to maximize and Min tries to minimize the probability of reaching sink_1.

$$
\mathrm{Time}_{\mathrm{det}}(n,k)\le 2^{O(k)}\,\mathrm{poly}(n).
$$

Does there exist a deterministic algorithm that computes the exact optimal values and positional optimal strategies of every n-vertex simple stochastic game with k random vertices in time 2^(O(k)) poly(n)?

## What the evidence establishes

- **Gimbert & Horn · 11 Dec 2007** · [Theorem 3, p. 11, and Conclusion, p. 17, p. 17](<https://arxiv.org/pdf/0712.1765v1#page=17>) — Proves simple stochastic games with k random vertices are fixed-parameter tractable in O(k! poly(n)) time via permutations of random-vertex values and asks whether 2^(O(k)) poly(n) is achievable.
- **Auger et al. · 16 Jan 2019** · [Theorem 9 and Section 4, pp. 12–15, p. 14](<https://arxiv.org/pdf/1901.05316v1#page=14>) — Improves strategy iteration via Bland's rule on random vertices to O(2^k k^(k/2) poly(n)) (still super-exponential in k) without reaching 2^(O(k)) poly(n).

Randomized subexponential algorithms in total vertex count n do not resolve the deterministic parameterized bound in k. The algorithm must handle arbitrary binary-encoded stopping or general simple stochastic games with k random vertices.

## Source

Hugo Gimbert, Florian Horn · [Solving Simple Stochastic Games with Few Random Vertices](<https://arxiv.org/pdf/0712.1765v1#page=17>) · arXiv 0712.1765v1 · Conclusion, p. 17.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-601) · [All questions](../../../README.md)

# Is the earliest new discovery always a good choice on changing trees?

FRL-549 · Revision 1 · Conjecture · Adapted from the formulation of 5 Aug 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-549.html)

Planning › Temporal graph exploration · Independent random tree snapshots · Ratio to optimal covering time

A network changes at every step. Even with advance knowledge of which links will open, it is unclear whether visiting the next reachable unvisited vertex wastes too much time later.

## Formulation

For each n, choose any probability law on labeled spanning trees on [n]. An infinite sequence of snapshots is sampled independently from this law. In time step i a walker can wait or traverse one edge of snapshot i. The whole sequence is available for planning. Write T_exp for the smallest number of steps needed to visit every vertex, allowing the optimal walk to choose its start. Fix the greedy start before sampling and count it as visited at time zero. At each discovery, find the earliest future time at which a still-unvisited vertex can be reached from the current position. Follow an earliest-arrival temporal path to such a vertex, then repeat. Among all paths attaining the earliest time, take the lexicographically first vertex sequence, including repeated vertices for waits. Let T_greedy be its completion time.

$$
\exists C<\infty:\quad \Pr(T_{\mathrm{greedy}}\le C T_{\mathrm{exp}})\longrightarrow 1
$$

Is there a universal constant C for which the displayed probability tends to one for every sequence of snapshot laws and prescribed starts? The authors leave ties unspecified. This version fixes a lexicographic rule.

## What the evidence establishes

- **Baguley et al. · 5 Aug 2025** · [Theorems 1.1–1.2, p. 4](<https://arxiv.org/pdf/2508.03361v1#page=4>) — Offline optimal exploration takes order at most n to the power 3/2 with high probability in general, and order at most the number of underlying edges when that is smaller.
- **Bastide et al. · 19 Oct 2026** · [Theorem 1.7 and preceding discussion, p. 5](<https://arxiv.org/pdf/2511.22604v2#page=5>) — One can choose a vertex order from the law alone and bound the sum of expected travel times between successive vertices. This differs from repeatedly choosing whichever new vertex is reached soonest on the actual snapshots.
- **Baguley et al. · 5 Aug 2025** · [Proposition 5.13, p. 37](<https://arxiv.org/pdf/2508.03361v1#page=37>) — In one random star family, every online rule needs order n squared time with high probability. This information restriction is absent from earliest-arrival exploration.
- **Meintrup · 21 Dec 2026** · [Theorem 1 and Proposition 2, p. 2](<https://arxiv.org/pdf/2612.34952v1#page=2>) — A different, polynomial-time offline algorithm gives a bound in terms of the size and degree of an arbitrary connected snapshot sequence. It does not bound the ratio of the greedy walk to the optimum for that sequence.

The greedy rule uses future snapshots, and the probability is over independent draws of trees. The comparison is to the best offline walk on the realized sequence.

## Source

Samuel Baguley, Andreas Göbel, Nicolas Klodt, George Skretas, John Sylvester, Viktor Zamaraev · [Temporal Exploration of Random Spanning Tree Models](<https://arxiv.org/pdf/2508.03361v1#page=8>) · arXiv 2508.03361v1 · Section 1.3, Conjecture 1.4. Section 2, p. 9, defines the optimal benchmark., p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-549) · [All questions](../../../README.md)

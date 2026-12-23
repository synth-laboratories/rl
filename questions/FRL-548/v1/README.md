# Can a walker cover changing trees in O(n√d) steps?

FRL-548 · Revision 1 · Conjecture · Posed 5 Aug 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-548.html)

Planning › Temporal graph exploration · Independent bounded-degree tree snapshots · Offline completion time

Each snapshot is a tree with a degree cap, but different trees can expose entirely different edges. How fast can an offline navigator cover the resulting network?

## Formulation

For each n, choose any probability law on labeled spanning trees on [n]. An infinite sequence of snapshots is sampled independently from this law. In time step i a walker can wait or traverse one edge of snapshot i. The whole sequence is available for planning. Write T_exp for the smallest number of steps needed to visit every vertex, allowing the optimal walk to choose its start. For each n, let d_n be a bound between 2 and n−1 on the maximum degree of every tree in the support.

$$
\exists C<\infty:\quad \Pr(T_{\mathrm{exp}}\le C n\sqrt{d_n})\longrightarrow 1
$$

Does the same constant C work for every sequence of degree caps and snapshot laws as n tends to infinity?

## What the evidence establishes

- **Baguley et al. · 5 Aug 2025** · [Theorem 1.1, p. 4](<https://arxiv.org/pdf/2508.03361v1#page=4>) — With high probability, an optimal walk finishes in O(n√n) steps under every snapshot law. This reaches the proposed order when d grows in proportion to n.
- **Baguley et al. · 5 Aug 2025** · [Theorem 5.12, p. 35](<https://arxiv.org/pdf/2508.03361v1#page=35>) — For odd degree caps at least five and suitable orders there are snapshot laws for which the time exceeds n times the square root of the cap divided by fifty with high probability.
- **Bastide et al. · 19 Oct 2026** · [Theorem 1.6 and Corollary A.3, p. 25, p. 5](<https://arxiv.org/pdf/2511.22604v2#page=5>) — For independent connected snapshots of maximum degree d, the exploration time is at most of order d n log³(n) in expectation and with high probability. Their Conjecture 1.2 restates the square-root target for trees.
- **Baguley et al. · 5 Aug 2025** · [Theorem 1.2, p. 4](<https://arxiv.org/pdf/2508.03361v1#page=4>) — A bound linear in the number of edges in the union applies when that union is sparse enough. A degree cap within snapshots need not impose that condition.
- **Meintrup · 21 Dec 2026** · [Theorem 1 and Proposition 2, p. 2](<https://arxiv.org/pdf/2612.34952v1#page=2>) — For any sequence of connected snapshots with maximum degree d, a polynomial-time algorithm needs at most order n d log³(1+n/d) steps. At fixed d, this still allows logarithmic overhead.

The degree cap applies within each tree. Degrees in the union may be larger. The covering walk can use future snapshots.

## Source

Samuel Baguley, Andreas Göbel, Nicolas Klodt, George Skretas, John Sylvester, Viktor Zamaraev · [Temporal Exploration of Random Spanning Tree Models](<https://arxiv.org/pdf/2508.03361v1#page=7>) · arXiv 2508.03361v1 · Section 1.3, Conjecture 1.3, pp. 7–8, p. 7.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-548) · [All questions](../../../README.md)

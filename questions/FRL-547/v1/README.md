# Must a shortcut change the worst-case cover time?

FRL-547 · Revision 1 · Conjecture · Posed 19 Aug 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-547.html)

Markov chains › Random walks · Worst-start walk with one inserted edge · Expected cover time

Adding a shortcut can change which vertex is hardest to start from. Can the worst expected time stay exactly the same?

## Formulation

Take a finite connected simple undirected graph G and distinct nonadjacent vertices u and v. Every edge has unit weight. From a starting vertex s, simple random walk chooses a neighbor uniformly at each step. Let C(G,s) be the expected number of steps until every vertex has been visited, counting s as visited at time zero. Insert one unit edge uv and compare the same walk rule on the two graphs. Put C_max(G) = max_s C(G,s), taking the maximum anew in each graph.

$$
C_{\max}(G+uv)\ne C_{\max}(G)
$$

Does the inequality hold for every such graph and nonedge? The conjecture allows both increases and decreases in the maximum expected cover time.

## What the evidence establishes

- **Si · 19 Aug 2026** · [Theorem 6.4, p. 25](<https://arxiv.org/pdf/2608.27474v1#page=25>) — An exact rational census rules out equality on connected simple graphs through seven vertices and on trees with eight or nine vertices.
- **Si · 19 Aug 2026** · [Lemma 6.1 and subsequent examples, p. 24](<https://arxiv.org/pdf/2608.27474v1#page=24>) — The exact worst-start comparison allows the maximizing vertex to move. Small examples show that the maximum can move while the value increases or decreases.
- **Barlow et al. · 17 Aug 2010** · [Proposition 1.4, p. 4](<https://arxiv.org/pdf/1001.0609v2#page=4>) — After one edge insertion, the new worst-start expectation is at most four times the old one. This upper bound permits equality.
- **Aghazadeh · 3 Nov 2026** · [Theorem 2, p. 2](<https://arxiv.org/pdf/2610.38998v2#page=2>) — Comparing a single worst-start cover time to an input rational threshold is #P-hard under polynomial-time Turing reductions. The threshold here is supplied as input, without a one-edge comparison graph.

The two maxima may use different starting vertices. The conjecture concerns a single edge of unit weight.

## Source

Ian Meng Si · [Nonlocality of Cover-Time Changes Under Edge Addition](<https://arxiv.org/pdf/2608.27474v1#page=24>) · arXiv 2608.27474v1 · Conjecture 6.3, equation (6.3), p. 24.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-547) · [All questions](../../../README.md)

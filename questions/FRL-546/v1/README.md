# Must a shortcut change the cover time from every starting point?

FRL-546 · Revision 1 · Conjecture · Posed 19 Aug 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-546.html)

Markov chains › Random walks · Fixed-start walk with one inserted edge · Expected cover time

A new edge can help a random walk discover distant vertices or make it revisit familiar ones. Can those effects exactly cancel in the mean?

## Formulation

Take a finite connected simple undirected graph G and distinct nonadjacent vertices u and v. Every edge has unit weight. From a starting vertex s, simple random walk chooses a neighbor uniformly at each step. Let C(G,s) be the expected number of steps until every vertex has been visited, counting s as visited at time zero. Insert one unit edge uv and compare the same walk rule on the two graphs.

$$
C(G+uv,s)\ne C(G,s)
$$

Is the expected cover time always different after the edge is added, for every such graph, nonedge and start s? The starting point may be u or v. Either direction of change is allowed.

## What the evidence establishes

- **Si · 19 Aug 2026** · [Theorem 6.4, p. 25](<https://arxiv.org/pdf/2608.27474v1#page=25>) — An exact rational census rules out equality on connected simple graphs through seven vertices and on trees with eight or nine vertices.
- **Si · 19 Aug 2026** · [Theorem 1.1, p. 2](<https://arxiv.org/pdf/2608.27474v1#page=2>) — The fixed-start response can have either sign even when marked neighborhoods and several scalar statistics agree across two graphs.
- **Si · 19 Aug 2026** · [Theorem 4.3, pp. 17–18, and Corollary 4.6, p. 20, p. 17](<https://arxiv.org/pdf/2608.27474v1#page=17>) — As a function of the new conductance, the change from a fixed start is rational and nonconstant. That still allows a zero at the prescribed conductance of one.
- **Aghazadeh · 3 Nov 2026** · [Theorem 1, p. 2](<https://arxiv.org/pdf/2610.38998v2#page=2>) — Even deciding whether one fixed-start expectation crosses a supplied rational threshold is #P-hard under polynomial-time Turing reductions. Here the comparison value comes from inserting a single edge.

The assertion concerns an absent edge inserted at weight one and the same start before and after insertion. An identity for a different weight or for a maximum over starts addresses a different comparison.

## Source

Ian Meng Si · [Nonlocality of Cover-Time Changes Under Edge Addition](<https://arxiv.org/pdf/2608.27474v1#page=24>) · arXiv 2608.27474v1 · Conjecture 6.2, equation (6.2), p. 24.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-546) · [All questions](../../../README.md)

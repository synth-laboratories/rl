# Can the same local shortcut help on one map and hurt on another?

FRL-158 · Revision 1 · Open question · Posed 19 Aug 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-158.html)

Markov chains › Graph exploration · Simple random walks · Sign of cover-time change

Adding a shortcut can speed up or slow down a random walk that must visit every vertex. Can two maps of the same size give opposite results even when the areas around the shortcut and start look identical?

## Formulation

Take a finite connected simple undirected graph G with distinct marked vertices s,u,v, where uv is a nonedge. A simple random walk chooses a neighbor uniformly. Let C(G,s) be the expected time until every vertex has been visited from s, including s at time zero. Adding the unit edge uv changes this by Δ=C(G+uv,s)−C(G,s). For each integer r≥1, compare two graphs of equal order. The induced subgraphs on the unions of the three radius-r neighborhoods in the original graphs must be isomorphic, preserving the marks and every visible vertex’s full-graph degree. In both graphs the three marks have degree one, the nearer of u and v is two steps from s and the unit-edge effective resistance between u and v is two.

$$
\forall r\ge1\;\exists (G_-,s_-,u_-,v_-),(G_+,s_+,u_+,v_+):\quad |V(G_-)|=|V(G_+)|,\quad \Delta_-<0<\Delta_+
$$

Can two configurations satisfying all the matching conditions have strictly opposite changes in expected cover time for every observation radius r? A matched pair at a given radius would make the sign impossible to predict from the listed information alone at that radius.

## What the evidence establishes

- **Si · 19 Aug 2026** · [Theorem 1.1, p. 2](<https://arxiv.org/pdf/2608.27474v1#page=2>) — Si constructs opposite-sign examples for every radius with matching neighborhoods, marked degrees, distance and resistance. The two graphs have different numbers of vertices.
- **Si · 19 Aug 2026** · [Theorem 5.1, p. 20](<https://arxiv.org/pdf/2608.27474v1#page=20>) — Si derives the change for every starting vertex in a path with two pendant shortcut endpoints. Changing the starting vertex can change the sign within a single graph.
- **Barlow et al. · 17 Aug 2010** · [Proposition 1.4 and preceding example, p. 4](<https://arxiv.org/pdf/1001.0609v2#page=4>) — Barlow and colleagues show that adding an edge can increase the worst-start cover time, and that a single added edge increases it by at most a factor of four.
- **Jinnai et al. · Jun 2019** · [Section 4, spectral rule, p. 4](<https://proceedings.mlr.press/v97/jinnai19b/jinnai19b.pdf#page=4>) — Jinnai and colleagues choose a shortcut using a global graph eigenvector and analyze a worst-start cover-time bound.

Replacing the fixed start with the worst start or counting primitive moves used to execute the shortcut changes the quantity being compared.

## Source

Ian Meng Si · [Nonlocality of Cover-Time Changes Under Edge Addition](<https://arxiv.org/pdf/2608.27474v1#page=25>) · arXiv 2608.27474v1 · Section 7, Problem 2, p. 25.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-158) · [All questions](../../../README.md)

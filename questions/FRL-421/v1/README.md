# Can a walker find an unknown goal in time linear in the nearby edges?

FRL-421 · Revision 1 · Open question · Posed 28 Oct 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-421.html)

Exploration › Unknown map search · Locally finite labelled graphs · Edge traversals

A mobile agent searches an initially unmapped graph for a hidden stationary goal whose distance is unknown. Can arrival be guaranteed in time proportional to the size of the part of the graph near the goal distance?

## Formulation

Let G be a simple connected undirected unweighted graph, finite or countably infinite, with finite degree at every vertex. Vertices have distinct positive integer labels and the incident edges at each vertex have ports numbered from zero to its degree minus one. A deterministic agent with unbounded memory starts at s and sees the current degree. Upon traversing a selected port it learns the destination label, degree and incoming port, and detects the treasure if present. The map, treasure location g and distance d from s to g are unknown. There are no movement-budget restrictions. For d above one, let e_G(d) count edges having an endpoint strictly closer than d to s. Let L_A be the number of edge traversals until g is first visited.

$$
\exists A,\ C>0\quad\forall G,s,g\text{ with }d_G(s,g)>1:\ L_A(G,s,g)\le C\,e_G(d_G(s,g))
$$

Can one deterministic algorithm have a uniform linear travel bound across all such graphs, label and port assignments, and target placements? The original authors ask to remove the logarithmic factor. This question uses their unrestricted movement model.

## What the evidence establishes

- **Bouchard et al. · 13 Feb 2021** · [Proposition 2.1, p. 6](<https://arxiv.org/pdf/2010.14916v5#page=6>) — For every search algorithm, radius and feasible size and density parameters, there are graphs forcing at least e_G(d) − 1 traversals for a target within radius d, even with the radius supplied.
- **Bouchard et al. · 13 Feb 2021** · [Theorem 5.1, p. 28](<https://arxiv.org/pdf/2010.14916v5#page=28>) — A deterministic algorithm finds the treasure at cost of order e_G(d) log d in the unrestricted model.
- **Awerbuch et al. · 1 Aug 1999** · [Theorems 5 and 6, p. 17](<https://www.cs.bu.edu/fac/betke/papers/Awerbuch-Betke-Rivest-Singh-InfComp1999.pdf#page=17>) — An earlier search algorithm costs O(E + V^(1+o(1))) for E edges and V vertices in a region of radius d + o(d). The enlarged region can contain far more edges than the radius-d region.
- **Pattanayak & Pelc · 2 Oct 2023** · [Theorem 2.1, p. 6](<https://arxiv.org/pdf/2310.01136v1#page=6>) — A universal algorithm for graphs allowing infinite-degree vertices attains a bound linear in a path-type quantity derived from port numbers and path length. This quantity is different from e_G(d).

Seeing adjacent node identifiers before traversal, receiving a map, or removing distinct node labels changes the information model.

## Source

Sébastien Bouchard, Yoann Dieudonné, Arnaud Labourel, Andrzej Pelc · [Almost-Optimal Deterministic Treasure Hunt in Arbitrary Graphs](<https://arxiv.org/pdf/2010.14916v5#page=35>) · arXiv 2010.14916v5 · Section 7, Conclusion, final sentence, p. 35.

[Original formulation · October 2020 preprint, p. 34](<https://arxiv.org/pdf/2010.14916v1#page=34>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-421) · [All questions](../../../README.md)

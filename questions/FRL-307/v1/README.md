# Can each wrong distance hint add only a constant to goal-search travel?

FRL-307 · Revision 1 · Conjecture · Posed 29 Dec 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-307.html)

Planning › Learning-augmented navigation · Known graph, hidden goal · Excess travel

A route planner knows the map and receives a predicted distance to the goal at every vertex. The authors conjecture that the number of wrong predictions and the geometry of the map are enough to bound the additional travel.

## Formulation

A finite connected undirected graph G has unit-length edges and shortest-path distance d. Its doubling dimension α is the least number such that each metric ball can be covered by at most 2^α balls of half its radius. A walker starts at r, knows G and receives an integer distance prediction f(v) for every vertex v. The goal g is hidden and recognized on a visit. Let e count the vertices v with f(v) unequal to d(v,g). The planner receives only the map, start and predictions. It pays one per edge traversal, including repeat traversals, until it reaches g. Computation time is unrestricted.

$$
\operatorname{cost}(G,r,g,f)\le d(r,g)+2^{O(\alpha)}e
$$

Can a deterministic planner, as in the preceding results, satisfy the bound for every graph, start, goal and prediction function with absolute constants in the exponent? The coefficient on d(r,g) is one. For fixed doubling dimension the extra travel would be linear in the number of wrong hints, independent of their magnitudes.

## What the evidence establishes

- **Banerjee et al. · Jan 2023** · [Theorem 4, p. 18](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol251-itcs2023/LIPIcs.ITCS.2023.12/LIPIcs.ITCS.2023.12.pdf#page=18>) — The full-map planner pays at most shortest-path distance plus a term quadratic in the number of wrong hints, times a factor exponential in the doubling dimension. Its tree bound is linear in that count times the maximum degree.
- **Banerjee et al. · Jan 2023** · [Theorem 32, p. 20](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol251-itcs2023/LIPIcs.ITCS.2023.12/LIPIcs.ITCS.2023.12.pdf#page=20>) — The planner on graphs with positive integer edge lengths pays shortest-path distance plus a term linear in the sum of absolute prediction errors, with a factor exponential in the doubling dimension. This sum can be much larger than the number of wrong hints even with unit edges.
- **DePavia et al. · 27 Feb 2024** · [Lemma 10 and Appendix C, Lemma 24 on PDF page 28, p. 7](<https://proceedings.mlr.press/v238/depavia24a/depavia24a.pdf#page=7>) — If an unweighted graph embeds into a path with metric distortion ρ, the planner pays at most d(r,g)+O(ρe). Bounded doubling dimension alone allows the path-embedding distortion to grow with graph size.

A walker receiving incident edges and nearby predictions as it discovers vertices faces the paper’s separate online exploration problem.

## Source

Siddhartha Banerjee, Vincent Cohen-Addad, Anupam Gupta, Zhouzi Li · [Graph Searching with Predictions](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol251-itcs2023/LIPIcs.ITCS.2023.12/LIPIcs.ITCS.2023.12.pdf#page=4>) · ITCS 2023 · Section 1.1, paragraph after Theorem 4, p. 4.

[Original conjecture · December 2022 preprint, p. 3](<https://arxiv.org/pdf/2212.14220v1#page=3>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-307) · [All questions](../../../README.md)

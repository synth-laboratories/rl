# Can a fixed shortcut budget approximate the shortest average round trip?

FRL-265 · Revision 1 · Open question · Posed 9 Dec 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-265.html)

Optimization › Exploration graph augmentation · Unit-resistance graph · Final resistance ratio

Suppose an agent explores by choosing uniformly among moves and shortcuts. Balic asks whether a polynomial-time algorithm can choose a fixed number of shortcuts whose average round-trip time is within a constant factor of the best achievable with that budget.

## Formulation

Input a finite connected simple undirected graph G=(V,E) with at least two vertices and unit resistance on every edge. Let C(G) be all missing unordered vertex pairs, and let k be an input integer from zero to the size of C(G). Output a set F of exactly k distinct pairs in C(G). Write K(H) for the sum over all unordered pairs of vertices of their effective resistance in H, defined by treating each edge as a unit resistor. The benchmark is the smallest K(G+S) over sets S of exactly k admissible additions. The approximation factor must be independent of the graph and k.

$$
|F|=k,\qquad K(G+F)\le A\min_{S\subseteq C(G),\ |S|=k} K(G+S)\qquad (A\text{ universal})
$$

The running time must be polynomial in the full input with k variable. For a uniform-neighbor walk, mean round-trip time over all distinct state pairs is proportional to total resistance at a fixed number of edges. In the exploration interpretation, a shortcut is a pair of opposite deterministic point options and either direction counts as one decision.

## What the evidence establishes

- **Balic · 9 Dec 2026** · [Section 1.1, Theorems 1–2 and Corollary 1, p. 2](<https://arxiv.org/pdf/2612.14559v1#page=2>) — For each fixed budget of at least two, the exact greedy rule has an unbounded final-cost ratio on some graphs, even with an optimal choice of the remaining edges after the first greedy step. Its gain fraction on the same family approaches one.
- **Yalamanchili & Bhaskara · 7 Dec 2026** · [Theorem 5.1, p. 20](<https://arxiv.org/pdf/2612.12105v1#page=20>) — A polynomial-time method for simple graphs uses at most twice the budget times one plus an accuracy parameter. Its final resistance bound has both a multiplicative factor and an additive term of n times n minus one.
- **Yalamanchili & Bhaskara · May 2026** · [Theorem 2 on p. 2 and proof in §4 on p. 6, p. 6](<https://raw.githubusercontent.com/mlresearch/v300/main/assets/yalamanchili26a/yalamanchili26a.pdf#page=6>) — An earlier algorithm obtains a factor of four plus an accuracy parameter by adding on the order of k log k edges, for fixed accuracy, and allows parallel edges.
- **Kooij & Achterberg · Oct 2023** · [Theorem 2, p. 2](<https://pure.tudelft.nl/ws/portalfiles/portal/163265615/1_s2.0_S0167637723001669_main.pdf#page=2>) — Exact optimization is NP-hard. This hardness result leaves constant-factor approximation with the original budget possible.

The round-trip interpretation counts decisions with identical final budgets. Primitive execution time with variable option duration and time to visit every state give different objectives.

## Source

Nikola Balic · [Unbounded Cost-Ratio Gaps and Cost–Gain Separation for Greedy Kirchhoff-Index Edge Augmentation](<https://arxiv.org/pdf/2612.14559v1#page=13>) · arXiv 2612.14559v1 · Section 7, open problem 5, first algorithmic question, p. 13.

[Earlier broader approximation question · Yalamanchili and Bhaskara, AISTATS 2026 §1.1 p. 2](<https://raw.githubusercontent.com/mlresearch/v300/main/assets/yalamanchili26a/yalamanchili26a.pdf#page=2>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-265) · [All questions](../../../README.md)

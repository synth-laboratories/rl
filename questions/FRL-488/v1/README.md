# Can clique size bound mistakes when the learner picks the next vertex?

FRL-488 · Revision 1 · Conjecture · Posed 2 Sept 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-488.html)

Learning theory › Self-directed learning · Graph halfspaces · Worst-case mistakes

A learner sees an entire graph and can decide which vertex to predict next. If both labels form convex regions, can a small maximum clique alone keep mistakes bounded, even on arbitrarily large graphs?

## Formulation

Let G=(V,E) be a finite nonempty connected simple undirected graph with unit edge lengths. For a binary labeling y of V, require that every shortest path between vertices with the same label consists entirely of vertices with that label. Write H(G) for these labelings and ω(G) for the number of vertices in a largest clique. Both constant labelings are allowed, following the binary map in Section 2. The learner knows G and the promise. Each round it chooses any remaining vertex, predicts its label and sees the correct label. After every vertex has been predicted once, count its mistakes. A deterministic strategy A can use all previous feedback and has no computation limit. For fixed y let M(A,y) be this count.

$$
\forall G,\qquad \min_A\max_{y\in\mathcal H(G)} M(A,y)\ \leq\ \omega(G)+1
$$

Can the learner always meet this bound? A negative answer needs a graph for which every ordering and prediction strategy incurs more mistakes on some admissible labeling. The first preprint calls the target a conjecture. The conference paper describes an upper bound as a possibility. We ask for that guarantee across graphs, without asserting equality on each graph.

## What the evidence establishes

- **Sokolov et al. · 24 Feb 2025** · [Section 3, Proposition 2, p. 5](<https://raw.githubusercontent.com/mlresearch/v272/main/assets/sokolov25a/sokolov25a.pdf#page=5>) — Version-space halving gives a bound of order h(G) log n on an n-vertex graph, with h(G) the largest clique minor. The bound retains a graph-size term and uses the minor parameter.
- **Sokolov et al. · 24 Feb 2025** · [Theorem 8, with Proposition 10 on p. 9, p. 8](<https://raw.githubusercontent.com/mlresearch/v272/main/assets/sokolov25a/sokolov25a.pdf#page=8>) — GOOD4 runs in polynomial time and bounds mistakes by 3(h(G)+1)⁴ ln n. The existential lower bound in terms of h(G) concerns selected graphs. It does not establish the same difficulty for every graph with a large clique minor.
- **Sokolov et al. · 24 Feb 2025** · [Section 3.3, Corollary 13 and Proposition 14, p. 10](<https://raw.githubusercontent.com/mlresearch/v272/main/assets/sokolov25a/sokolov25a.pdf#page=10>) — For chordal and circular-arc graphs the polynomial-time bound becomes O(ω(G)⁴ ln n). On bipartite graphs two mistakes suffice, independent of size.
- **Sokolov et al. · 24 Feb 2025** · [Section 5, Open problems, p. 12](<https://raw.githubusercontent.com/mlresearch/v272/main/assets/sokolov25a/sokolov25a.pdf#page=12>) — The authors revisit the clique target and separately raise concerns about efficient implementation. They point to weakly median graphs as a positive case.
- **Thiessen · 7 Apr 2026** · [Section 6.4, Corollary 6.12, printed p. 113, p. 127](<https://repositum.tuwien.at/bitstream/20.500.12708/229810/1/Thiessen%20Maximilian%20-%202026%20-%20Learning%20in%20Graphs%20Convexity%20Spaces%20and%20Beyond.pdf#page=127>) — Thiessen obtains another polynomial-time bound. Once the learner finds a cut edge, the number of vertices whose label remains ambiguous controls further mistakes. This parameter can grow even on planar graphs with bounded clique number.

This is a self-directed prediction problem with full label feedback. The learner pays for errors and may visit any remaining vertex. An active learner charged per query and an agent forced to move along edges face different costs. Requiring convexity along every induced path would also change the admissible labelings.

## Source

Georgy Sokolov, Maximilian Thiessen, Margarita Akhmejanova, Fabio Vitale, Francesco Orabona · [Self-Directed Learning of Convex Labelings on Graphs](<https://arxiv.org/pdf/2409.01428v1#page=10>) · arXiv 2409.01428v1 · Section 6, Open problems, with the protocol in Section 2 on pp. 3–4, p. 10.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-488) · [All questions](../../../README.md)

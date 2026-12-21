# Can a planner efficiently find a simple grid path through required vertices?

FRL-136 · Revision 1 · Open question · Posed 26 Apr 2018 · [FrontierRL](https://frontierrltheory.com/questions/frl-136.html)

Planning › Combinatorial path planning · Rectangular checkpoint puzzles · Decision complexity

A puzzle in The Witness asks for a simple path through marked grid vertices. Can a planner decide efficiently whether all of the marks can be visited in a single route?

## Formulation

The board is an explicit full rectangular grid graph with horizontal and vertical edges between adjacent vertices. The input gives one or more allowable start vertices, one or more allowable exit vertices on the boundary, and a set R of marked vertices anywhere on the board. The start may be in the interior. The exit vertices are where the game's exit caps attach to the grid. The required vertices are the puzzle's vertex hexagons and its only clues. Every grid edge is available. Decide whether there is a simple path P from an allowable start to an allowable exit with every marked vertex on P. The visiting order is unrestricted.

$$
\{(G,S,T,R):\exists\text{ simple }S\text{-to-}T\text{ path }P\text{ with }R\subseteq V(P)\}\in\mathrm P
$$

Here G is the full rectangular grid, S and T are the allowed start and exit sets, and R is the set of required vertices. Does a deterministic polynomial-time decision algorithm exist for all such inputs?

## What the evidence establishes

- **Abel et al. · Nov 2020** · [Observation 3.2, p. 7](<https://erikdemaine.org/papers/Witness_TCS/paper.pdf#page=7>) — Marking required vertices gives an NP-complete puzzle if edges may also be blocked.
- **Abel et al. · Nov 2020** · [Theorem 3.4, p. 8](<https://erikdemaine.org/papers/Witness_TCS/paper.pdf#page=8>) — Even on a full rectangle, requiring specific edges instead of vertices makes the puzzle NP-complete.
- **Abel et al. · Nov 2020** · [Section 3.4, Theorem 3.6, p. 14](<https://erikdemaine.org/papers/Witness_TCS/paper.pdf#page=14>) — A polynomial-time algorithm handles marks on the board boundary with boundary endpoints. This special case allows broken edges.
- **Itai et al. · Nov 1982** · [Theorem 3.2, p. 11](<https://www.ibr.cs.tu-bs.de/courses/ws2526/ag/material/papers/Ch8/1982-Itai_GridGraphs.pdf?lang=en&theme=2019%2Findex.html#page=11>) — For a full rectangular grid with fixed endpoints, there is an efficient characterization for the case requiring every vertex.

Broken edges, required edges, and repeated visits each change the path problem.

## Source

Zachary Abel, Jeffrey Bosboom, Michael Coulombe, Erik D. Demaine, Linus Hamilton, Adam Hesterberg, Justin Kopinsky, Jayson Lynch, Mikhail Rudoy, Clemens Thielen · [Who witnesses The Witness? Finding witnesses in The Witness is hard and sometimes impossible](<https://erikdemaine.org/papers/Witness_TCS/paper.pdf#page=6>) · Theoretical Computer Science 839, author manuscript · Section 3, Open Problem 1, p. 6.

[Original formulation · April 2018 preprint, p. 8](<https://arxiv.org/pdf/1804.10193v1#page=8>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-136) · [All questions](../../../README.md)

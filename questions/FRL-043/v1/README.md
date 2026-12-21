# Can occasional control make exploration take linear time?

FRL-043 · Revision 1 · Open question · Posed 17 Dec 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-043.html)

Exploration › Cover time · Bounded-degree graphs · Steps to visit all vertices

An explorer usually takes a random exit. On a fixed fraction of moves it can choose the exit. If every room has only a few doors, can the explorer see the whole map in a constant number of moves per room on average?

## Formulation

Take any finite connected simple undirected graph on n vertices with maximum degree at most Δ. Independently at each step, a controller chooses a neighbor with probability ε. Otherwise the walk moves to a uniformly random neighbor. The controller knows the graph and may use the full history. Measure expected time to visit every vertex, optimized over strategies and taken in the worst starting position.

$$
T(G,\varepsilon)\le C(\Delta,\varepsilon)\,n
$$

Does this hold for every fixed positive ε below one and every fixed degree bound Δ, with a constant independent of graph size and shape? At least n − 1 moves are necessary.

## What the evidence establishes

- **Olesker-Taylor et al. · Jan 2026** · [Corollary 1.7, p. 4](<https://api.repository.cam.ac.uk/server/api/core/bitstreams/32740bdd-e2af-42e8-bf37-f5063283bc87/content#page=4>) — Bounded-degree regular expanders admit linear expected cover time. Problem 4.2 on page 11 asks for all bounded-degree graphs.
- **Bukh & Dubroff · 18 May 2026** · [Proposition 5, p. 3](<https://arxiv.org/pdf/2605.18712v1#page=3>) — A uniform polynomial bound on the number of vertices in balls of each radius also suffices for linear time.
- **Tung & Ueltzen · 27 Jul 2026** · [Corollary 1.3, p. 2](<https://arxiv.org/pdf/2607.25016v1#page=2>) — The general bound is proportional to Δ times n times the cube of log n, divided by ε.

The controller can select any neighbor only on the steps it controls. A walk that always chooses between two sampled neighbors has different information and different actions.

## Source

Sam Olesker-Taylor, Thomas Sauerwald, John Sylvester · [Time-Biased Random Walks and Robustness of Expanders](<https://arxiv.org/pdf/2412.13109v1#page=33>) · arXiv 2412.13109v1 · Open Problem 2, p. 33.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-043) · [All questions](../../../README.md)

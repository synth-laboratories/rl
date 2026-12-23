# Can a walk cover a graph quickly by aiming for the nearest unvisited vertex?

FRL-545 · Revision 1 · Open question · Adapted from the formulation of 18 May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-545.html)

Markov chains › Controlled random walks · Fixed-rate steering toward remaining states · Worst-start expected cover time

An exploration rule can keep directing its rare steering moves toward the nearest undiscovered state. Can this simple priority attain the near-linear bounds known for more general strategies?

## Formulation

Fix a degree cap Δ and an intervention probability ε in (0,1). Let G be any finite connected simple undirected graph with n vertices and maximum degree at most Δ. The walker knows G and remembers all visited vertices. Independently at each step it moves to a uniformly random neighbor with probability 1−ε. On an intervention step an eligible neighbor reduces by one the graph distance to the set of as-yet unvisited vertices. Choose uniformly among the eligible neighbors and stop once no vertices remain. Write T_greedy(G,s) for the expected number of steps to stop from s.

$$
\max_{s\in V(G)}T_{\mathrm{greedy}}(G,s)\le C_{\Delta,\varepsilon,\eta}\, n^{1+\eta}
$$

For each fixed Δ, ε and η positive, is there a finite constant C such that this holds for every such graph? The authors also ask about linear time and leave the tie rule open. This version uses a uniform choice among eligible neighbors.

## What the evidence establishes

- **Bukh & Dubroff · 18 May 2026** · [Theorem 3, p. 2](<https://arxiv.org/pdf/2605.18712v1#page=2>) — A general adaptive intervention strategy attains near-linear expected coverage at each fixed degree cap and positive intervention rate.
- **Tung & Ueltzen · 27 Jul 2026** · [Corollary 1.3, p. 2](<https://arxiv.org/pdf/2607.25016v1#page=2>) — If the walker can optimize over all history-dependent steering strategies before taking the worst start, the bound improves to order Δ n log³(n)/ε. The specified greedy rule lacks this guarantee.
- **Bukh & Dubroff · 18 May 2026** · [Proposition 4, p. 3](<https://arxiv.org/pdf/2605.18712v1#page=3>) — The best expected time to hit one fixed target is at most twice the edge count divided by ε. The proof steers toward that target. During coverage the target changes.
- **Bukh & Dubroff · 18 May 2026** · [Proposition 5, p. 3](<https://arxiv.org/pdf/2605.18712v1#page=3>) — A different adaptive strategy achieves linear cover time in graphs of uniform polynomial volume growth.
- **Olesker-Taylor et al. · Jan 2026** · [Corollary 1.7, p. 4](<https://api.repository.cam.ac.uk/server/api/core/bitstreams/32740bdd-e2af-42e8-bf37-f5063283bc87/content#page=4>) — Optimal adaptive steering achieves linear expected coverage on bounded-degree regular expanders. The guarantee leaves the performance of the nearest-unvisited rule open.

All steps count. The walker recalculates the nearest unvisited set after every move and makes each intervention along a shortest path to that set. The bound is uniform over graphs and starts at fixed Δ and ε.

## Source

Boris Bukh, Quentin Dubroff · [Faster random walks via infrequent steering](<https://arxiv.org/pdf/2605.18712v1#page=3>) · arXiv 2605.18712v1 · Section 1, paragraph following Proposition 4, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-545) · [All questions](../../../README.md)

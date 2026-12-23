# Can a vanishing amount of control make exploration linear?

FRL-544 · Revision 1 · Open question · Posed 17 Dec 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-544.html)

Markov chains › Controlled random walks · Adaptive occasional control of regular graphs · Worst-start expected cover time

Occasional choices can speed up a random walk. As the number of available neighbors grows, could a controller that acts on a vanishing fraction of steps still make exploration linear?

## Formulation

Consider a sequence of finite, connected, simple regular graphs Gₖ. Write nₖ for the number of vertices and dₖ for their common degree. Both must tend to infinity. The walker knows the graph, start and full history. At each step, an independent coin gives it control with probability εₖ in (0,1). On those steps it chooses a neighbor. Otherwise it moves to a uniformly random neighbor. Let T(Gₖ,εₖ) be the maximum over starts of the minimum expected time to visit every vertex, optimizing over adaptive strategies.

$$
\varepsilon_k\to0,\qquad T(G_k,\varepsilon_k)=O(n_k)
$$

Do there exist such a sequence of graphs and such intervention probabilities? The vertex counts may tend to infinity along any subsequence. Any cover requires at least nₖ−1 moves.

## What the evidence establishes

- **Olesker-Taylor et al. · Jan 2026** · [Theorem 1.9, p. 4](<https://api.repository.cam.ac.uk/server/api/core/bitstreams/32740bdd-e2af-42e8-bf37-f5063283bc87/content#page=4>) — If the intervention probability times the squared logarithm of the degree tends to zero, then the optimal expected cover time grows faster than the number of vertices.
- **Olesker-Taylor et al. · Jan 2026** · [Theorem 1.6 and Corollary 1.7, p. 4](<https://api.repository.cam.ac.uk/server/api/core/bitstreams/32740bdd-e2af-42e8-bf37-f5063283bc87/content#page=4>) — Fixed positive intervention rates suffice on bounded-degree regular expanders. Neither the degree nor the intervention rate varies as required here.
- **Bukh & Dubroff · 18 May 2026** · [Theorem 3, p. 2](<https://arxiv.org/pdf/2605.18712v1#page=2>) — For fixed degree cap and fixed positive intervention probability, an adaptive strategy gives a near-linear worst-start expectation. The result leaves the linear bound at vanishing intervention probability unresolved.
- **Tung & Ueltzen · 27 Jul 2026** · [Corollary 1.3, p. 2](<https://arxiv.org/pdf/2607.25016v1#page=2>) — On graphs of maximum degree Δ, adaptive steering gives an expected time of order at most Δ n log³(n)/ε. This allows a superlinear exploration time.
- **Dubroff & Kahn · 19 Nov 2021** · [Theorem 1.1, p. 1](<https://arxiv.org/pdf/2109.01237v2#page=1>) — With no interventions, covering any simple graph in a fixed linear number of steps has exponentially small probability.

The graph may be chosen to favor the controller. The intervention rate is an independent per-step probability, and the objective is the expected time from the worst starting vertex.

## Source

Sam Olesker-Taylor, Thomas Sauerwald, John Sylvester · [Time-Biased Random Walks and Robustness of Expanders](<https://api.repository.cam.ac.uk/server/api/core/bitstreams/32740bdd-e2af-42e8-bf37-f5063283bc87/content#page=12>) · SODA 2026 · Accepted manuscript · Section 4, Problem 4.5, p. 12.

[Original formulation · December 2024 preprint, p. 34](<https://arxiv.org/pdf/2412.13109v1#page=34>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-544) · [All questions](../../../README.md)

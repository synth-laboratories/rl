# How fast can a walker discover new sites when it favors familiar edges?

FRL-263 · Revision 1 · Open question · Posed 7 Sept 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-263.html)

Exploration › Visitation history · Integer lattices · Expected discovery count

A walker that favors edges it has already crossed may discover new sites much more slowly than an ordinary random walk. Bou-Rabee and Peres ask for a matching upper bound on the growth rate when that preference is strong.

## Formulation

Fix a dimension d of at least two and start one walker at the origin of the integer lattice. Each undirected nearest-neighbor edge initially has weight one. At each move, draw a neighbor with probability proportional to the current weight of the connecting edge. After the first crossing in either direction, set that edge's weight permanently to a fixed reinforcement level beta greater than one. Let the range R_n be the set of distinct sites visited through move n, including the origin. Take expectations over the walk for each fixed beta. The proposed threshold may depend on d, and the proposed upper-bound constant may depend on both beta and d.

$$
\forall d\ge2\ \exists\beta_d\ge1\ \forall\beta>\beta_d\ \exists C(\beta,d)<\infty\ \forall n\ge1:\quad\mathbb E_\beta|R_n|\le C(\beta,d)n^{d/(d+1)}
$$

Above some finite reinforcement threshold in each dimension, does the expected number of different sites visited grow at most as n to the power d over d plus one? The known lower bound would give the matching order at each fixed reinforcement strength.

## What the evidence establishes

- **Bou-Rabee & Peres · 7 Sept 2026** · [Section 1.1, Theorem 1.1, p. 2](<https://arxiv.org/pdf/2610.00090v1#page=2>) — For the same walk, the expected range is at least a dimension-dependent constant times the number of moves divided by beta, raised to the power d over d plus one. This holds uniformly over beta at least one.
- **Collevecchio & Tarrès · 4 Sept 2025** · [Theorem 1.1, p. 4](<https://arxiv.org/pdf/2509.04318v1#page=4>) — For the same walk, a previous tail bound showed that the range is unlikely to fall below a constant times n to the power d over d plus two. This is a weaker growth exponent.
- **Bou-Rabee & Peres · 24 Aug 2026** · [Section 1.1, Theorem 1.1 (continues on p. 3), p. 2](<https://arxiv.org/pdf/2608.23545v1#page=2>) — On the square lattice, a walker with independent uniform initial arrows that cycles through directions at each site has range of order n to the two thirds almost surely. That rule balances local departures by rotation.

Reinforcing visits to a site, maintaining a separate count of every crossing, or changing the edge weight after repeated crossings defines a different walk.

## Source

Ahmed Bou-Rabee, Yuval Peres · [Once-reinforced random walk on ℤ^d has range exponent at least d/(d+1)](<https://arxiv.org/pdf/2610.00090v1#page=13>) · arXiv 2610.00090v1 · Section 9, first question in Problem 1, p. 13.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-263) · [All questions](../../../README.md)

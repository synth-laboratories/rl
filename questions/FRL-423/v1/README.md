# Can hidden blocks in weighted outerplanar maps add only a logarithmic travel factor?

FRL-423 · Revision 1 · Open question · Posed 13 Feb 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-423.html)

Planning › Online goal navigation · Weighted outerplanar maps · Travel inflation

A traveler knows the map and the nominal traversal times, but discovers closed passages only upon arrival. Can the excess travel in any such outerplanar map be bounded logarithmically in the number of closures?

## Formulation

Let G be a known finite connected undirected outerplanar graph with positive rational edge weights and distinct terminals s and t. Outerplanar means that G admits a planar embedding in which every vertex lies on the outer face. An adversary fixes a hidden set F of at most k blocked edges, where k ≥ 1 is a parameter of the competitive bound, while leaving an open s-to-t path. Each visit to a vertex reveals which incident edges are blocked. A deterministic strategy A moves only along open edges using the nominal graph and its observations. Let L_A(G,F) denote its total travel cost to t and d_F(s,t) the shortest open s-to-t path cost. The guarantee is uniform over this family of graphs, weights, terminals and feasible blocked sets.

$$
\sup_{G,s,t,F:\,|F|\le k}\frac{L_A(G,F)}{d_F(s,t)}=O(\log(k+1))
$$

Does one deterministic strategy, given the nominal graph and endpoints, achieve the displayed bound uniformly over weighted outerplanar graphs? Use log(k+1) for k≥1. The offline comparison has complete blockage information.

## What the evidence establishes

- **Bergé & Salaün · 15 Nov 2022** · [Corollary 1, p. 9](<https://lig-membres.imag.fr/bergep/tcs_2023.pdf#page=9>) — The BYPASS strategy on arbitrarily weighted outerplanar graphs achieves a competitive bound of 2^(3/4) k + C for a universal constant C.
- **Beaudou et al. · 13 Feb 2025** · [Theorem 3, p. 3](<https://arxiv.org/pdf/2403.01872v3#page=3>) — Theorem 3 proves the lower bound exp(W((ln k)/2)) − 1, which grows on the order of log k divided by log log k. W is the Lambert W function.
- **Beaudou et al. · 13 Feb 2025** · [Theorems 1 and 2, p. 3](<https://arxiv.org/pdf/2403.01872v3#page=3>) — For unit-weighted outerplanar graphs the optimal uniform deterministic competitive ratio is nine.
- **Bergé et al. · 9 Oct 2026** · [Main result, p. 3](<https://arxiv.org/pdf/2610.13712v1#page=3>) — For unit-weighted solid grids a polynomial-time deterministic strategy achieves an optimal asymptotic ratio of order √k.

A complete tour of all vertices, closure forecasts or a randomized strategy against an oblivious adversary each changes the online problem.

## Source

Laurent Beaudou, Pierre Bergé, Vsevolod Chernyshev, Antoine Dailly, Yan Gerard, Aurélie Lagoutte, Vincent Limouzy, Lucas Pastor · [The Canadian Traveller Problem on unit-weighted and arbitrarily weighted outerplanar graphs](<https://arxiv.org/pdf/2403.01872v3#page=26>) · arXiv 2403.01872v3 · Section 5, Perspectives, third paragraph, p. 26.

[Earlier sublinear formulation · March 2024 preprint, p. 19](<https://arxiv.org/pdf/2403.01872v1#page=19>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-423) · [All questions](../../../README.md)

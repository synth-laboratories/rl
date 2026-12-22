# Can bounded passage-cut size make uncertain navigation constant-competitive?

FRL-422 · Revision 1 · Conjecture · Posed 4 Mar 2024 · [FrontierRL](https://frontierrltheory.com/questions/frl-422.html)

Planning › Online goal navigation · Bounded maximal cuts · Travel inflation

When no minimal set of blocked passages can be arbitrarily large, can a traveler always reach the goal within a constant factor of the shortest feasible path?

## Formulation

Let G be a known finite connected undirected graph with positive rational edge weights and distinct terminals s and t. An adversary fixes a hidden set F of at most k blocked edges, where k≥1 is an upper bound used to measure competitiveness, while leaving an open s-to-t path. The traveler learns the status of all incident edges at each visited vertex and traverses only open edges. A deterministic strategy chooses the next edge from the graph and its observations. Write L_A(G,F) for the total cost of its walk to t and d_F(s,t) for the shortest open s-to-t path cost. An inclusion-minimal (s,t)-edge cut disconnects the terminals upon deletion, but no proper subset does. Fix b ≥ 1 and let μ^E_max be the largest cardinality of any such cut in G. Require μ^E_max ≤ b.

$$
\sup_{G,s,t,F:\,\mu^E_{\max}\le b,\ |F|\le k}\frac{L_A(G,F)}{d_F(s,t)}\le C_b
$$

For every fixed b, does a deterministic strategy with polynomial running time achieve the displayed constant C_b for all blockage budgets, graph sizes and positive edge weights? We use the nominal graph and endpoints as the public input, as in the original problem definition. The cut parameter is the largest size among inclusion-minimal edge cuts.

## What the evidence establishes

- **Bergé & Salaün · 15 Nov 2022** · [Theorem 1, p. 2](<https://lig-membres.imag.fr/bergep/tcs_2023.pdf#page=2>) — For k greater than μ, the DETOUR strategy guarantees the ratio 2μ + √2(k − μ) + 1. This is linear in k at fixed μ.
- **Bergé & Salaün · 15 Nov 2022** · [Theorem 4, p. 8](<https://lig-membres.imag.fr/bergep/tcs_2023.pdf#page=8>) — Even fixing the largest minimal vertex cut at one can leave instances whose optimal deterministic ratio is 2k + 1.
- **Beaudou et al. · 13 Feb 2025** · [Section 5, discussion of weighted graph classes, p. 26](<https://arxiv.org/pdf/2403.01872v3#page=26>) — Weighted trees and cycles admit constant ratios, extending via the articulation-point reduction to cactus graphs.
- **Beaudou et al. · 13 Feb 2025** · [Theorem 3, p. 3](<https://arxiv.org/pdf/2403.01872v3#page=3>) — Arbitrary weighted outerplanar graphs have a growing Lambert W lower bound, ruling out a constant guarantee on that entire family.

Bounding only the smallest edge cut or changing to a vertex-cut parameter gives a different graph restriction.

## Source

Laurent Beaudou, Pierre Bergé, Vsevolod Chernyshev, Antoine Dailly, Yan Gerard, Aurélie Lagoutte, Vincent Limouzy, Lucas Pastor · [The Canadian Traveller Problem on unit-weighted and arbitrarily weighted outerplanar graphs](<https://arxiv.org/pdf/2403.01872v3#page=26>) · arXiv 2403.01872v3 · Section 5, Perspectives, final paragraph, p. 26.

[Original formulation · March 2024 preprint, p. 19](<https://arxiv.org/pdf/2403.01872v1#page=19>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-422) · [All questions](../../../README.md)

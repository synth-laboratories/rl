# Does a little steering beat quadratic time on every graph?

FRL-044 · Revision 1 · Conjecture · Posed 18 May 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-044.html)

Exploration › Cover time · Unrestricted degree · Exponent of cover time

Even a controller with a map must wait for a chance to intervene. If a room can have arbitrarily many exits, does steering a small share of moves still save a power of the map size?

## Formulation

Consider every connected simple undirected graph on n vertices. Independently with probability ε each step, a controller selects a neighbor using the graph and the history. All remaining moves choose a neighbor uniformly. Let T be the optimal worst-start expected time to visit every vertex.

$$
T(G,\varepsilon)<n^{2-c\varepsilon}
$$

Is there one absolute c greater than zero such that for each fixed ε between zero and one the bound holds for every sufficiently large n and every such graph? The size threshold may depend on ε.

## What the evidence establishes

- **Bukh & Dubroff · 18 May 2026** · [Proposition 1, p. 2](<https://arxiv.org/pdf/2605.18712v1#page=2>) — Every graph has a bound of order n raised to 2 plus a vanishing term. Some graphs require more than n raised to 2 − 100ε, divided by 256.
- **Tung & Ueltzen · 27 Jul 2026** · [Corollary 1.3, p. 2](<https://arxiv.org/pdf/2607.25016v1#page=2>) — A bound of order Δn times log cubed n divided by ε saves a power when the degree bound Δ is sufficiently small. For Δ of order n this does not give a subquadratic bound.

A saving that becomes arbitrarily small as the maximum degree grows would leave the conjecture unresolved. The constant multiplying ε in the exponent must also be independent of ε.

## Source

Boris Bukh, Quentin Dubroff · [Faster random walks via infrequent steering](<https://arxiv.org/pdf/2605.18712v1#page=2>) · arXiv 2605.18712v1 · Conjecture following Proposition 1, p. 2.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-044) · [All questions](../../../README.md)

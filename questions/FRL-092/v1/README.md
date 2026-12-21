# Can a fixed search order keep up with adaptive navigation?

FRL-092 · Revision 1 · Conjecture · Posed 6 Dec 2017 · [FrontierRL](https://frontierrltheory.com/questions/frl-092.html)

Planning › Adaptive graph search · Tree with uncertain passages · Adaptivity gap

A traveler searches a tree-shaped network for an open exit, learning which passages are open along the way. How much farther can a fixed search order travel than a policy that changes its order after each discovery?

## Formulation

Start at s in a known finite undirected graph G with nonnegative integer edge lengths. Deleting the goal t leaves a tree, and all edges to t have length zero. Each edge is independently open with a known rational probability and keeps that status throughout the trip. Visiting a vertex, including s, reveals all incident statuses. A fixed-order policy chooses a permutation before any status is revealed. It follows the unique tree paths toward the next unvisited vertex, discards vertices revealed to be unreachable, and takes any open exit as soon as it encounters one. An adaptive policy can choose the next edge using its full observation history. Cost is expected travel distance conditional on s being connected to t by open edges, an event of positive probability.

$$
\exists C<\infty\;\forall I:\quad \mathrm{NA}(I)\le C\,\mathrm{Opt}(I)
$$

For an admissible instance I, NA is the least conditional expected distance over fixed orders, and Opt is the least over policies that can react to the revealed statuses. Can one constant C work for all tree sizes, edge lengths and probabilities?

## What the evidence establishes

- **Ee & Sitters · 7 Jul 2018** · [Theorem 6, p. 8](<https://ir.cwi.nl/pub/27650/27650.pdf#page=8>) — A tree example with uncertain passages gives a fixed-order cost at least 1.0023 times the optimum with adaptive routing.
- **Ee & Sitters · 7 Jul 2018** · [Corollary 1, p. 6](<https://ir.cwi.nl/pub/27650/27650.pdf#page=6>) — Multi-target search on tree metrics has a (3.59 + ε)-approximation for polynomially bounded target probabilities. In the corresponding navigation model, only the zero-length edges to the goal can close.
- **Anagnostopoulos et al. · 4 Jul 2019** · [Section 3, Lemma 1, p. 7](<https://drops.dagstuhl.de/storage/00lipics/lipics-vol132-icalp2019/LIPIcs.ICALP.2019.136/LIPIcs.ICALP.2019.136.pdf#page=7>) — Adaptive probing can gain a linear factor on a spider graph when the objective is expected reward collected within a fixed budget. The navigation conjecture measures expected distance to an exit.

Both policies receive the same local observations and are evaluated under the same known edge law. The benchmark is the best adaptive navigator under that law.

## Source

Martijn van Ee, René Sitters · [Approximation and complexity of multi-target graph search and the Canadian traveler problem](<https://ir.cwi.nl/pub/27650/27650.pdf#page=11>) · Theoretical Computer Science 732, 2018 · Section 4, concluding conjecture, p. 11.

[Original formulation · van Ee's 2017 thesis, §5.4, PDF p. 74](<https://ir.cwi.nl/pub/28412/28412D.pdf#page=74>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-092) · [All questions](../../../README.md)

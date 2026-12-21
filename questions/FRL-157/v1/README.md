# Is choosing shortcuts that minimize cover time NP-hard?

FRL-157 · Revision 1 · Conjecture · Posed 16 Mar 2019 · [FrontierRL](https://frontierrltheory.com/questions/frl-157.html)

Exploration › Graph exploration · Undirected point options · Exact option selection

A pair of skills shuttling between two states acts as an extra edge in a graph model of exploration. How hard is it to choose the edges that make a random walk visit every state fastest?

## Formulation

The input gives a finite connected simple undirected graph G=(V,E) by its adjacency lists and an integer budget k between one and the number of missing edges. Add exactly k distinct nonedges F. A shortcut represents two opposite point options, each available only at its start and ending at the other vertex. A simple random walk on G+F chooses an incident edge uniformly at each decision. Each move costs one decision, including a shortcut. From start s, let τ be the first time every vertex has been visited, counting s at time zero. The objective is the largest expected value of τ over starting vertices.

$$
\max_{s\in V}\mathbb E_s[\tau_{G+F^*}]=\min_{F:\,|F|=k}\max_{s\in V}\mathbb E_s[\tau_{G+F}]
$$

Is returning an optimal set NP-hard under polynomial-time Turing reductions? The editorial convention fixes the budget exactly and gives the reduction only a minimizing set on each query. It must work for any choice among tied minimizers.

## What the evidence establishes

- **Jinnai et al. · Jun 2019** · [Section 4, opening and spectral rule, p. 4](<https://proceedings.mlr.press/v97/jinnai19b/jinnai19b.pdf#page=4>) — Jinnai and colleagues use a graph eigenvector to choose shortcut endpoints and analyze a spectral upper bound.
- **Mosk-Aoyama · Nov 2008** · [Theorem 1, p. 2](<https://cs.stanford.edu/people/damonma/papers/algconnaug.pdf#page=2>) — Mosk-Aoyama proves that the threshold problem for maximizing the second eigenvalue of the unnormalized Laplacian by adding edges is NP-complete.
- **Aghazadeh · 3 Nov 2026** · [Theorems 1 and 2, p. 2](<https://arxiv.org/pdf/2610.38998v2#page=2>) — Aghazadeh proves counting hardness under polynomial-time Turing reductions for comparing the exact expected cover time of a supplied graph to a rational threshold, including the worst-start objective.
- **Gionis et al. · 17 Dec 2026** · [Theorem L.1, p. 25](<https://arxiv.org/pdf/2612.26490v2#page=25>) — Gionis and colleagues prove NP-completeness for adding edges to minimize average time to first hit the other group of vertices. This objective stops the walk at that first hit.

Charging elapsed primitive steps and observing intermediate states along each option would change the walk and its cover objective.

## Source

Yuu Jinnai, Jee Won Park, David Abel, George Konidaris · [Discovering Options for Exploration by Minimizing Cover Time](<https://proceedings.mlr.press/v97/jinnai19b/jinnai19b.pdf#page=4>) · ICML 2019, PMLR 97 · Section 4, opening paragraph and Theorem 2, p. 4.

[First explicit NP-hardness formulation · March 2019 preprint, p. 4](<https://arxiv.org/pdf/1903.00606v2#page=4>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-157) · [All questions](../../../README.md)

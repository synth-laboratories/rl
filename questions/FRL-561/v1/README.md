# Is exact cover-time comparison #P-hard on trees?

FRL-561 · Revision 1 · Open question · Adapted from the formulation of 28 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-561.html)

Markov chains › Random-walk cover time · Simple random walk on an explicitly given finite tree · Exact threshold comparison for the expected time to visit every vertex

How hard is it to decide whether a random walk will visit every vertex within a given number of steps on average? On trees, a deterministic approximation runs in time polynomial in the number of vertices and the inverse relative-error tolerance. The question concerns exact comparisons.

## Formulation

An input consists of a finite simple undirected unweighted tree T given by adjacency lists, a designated vertex s, and a rational threshold q with a signed numerator and positive denominator, both encoded in binary. Start a discrete-time simple random walk X at s and choose each step uniformly among the current vertex’s neighbors. Let C(T,s) be the expected first time at which every vertex has been visited, counting s as visited at time zero. A one-vertex tree has cover time zero.

$$
L_{\mathrm{tree}}=\bigl\{(T,s,q): C(T,s)\le q\bigr\}.
$$

Is this language #P-hard under polynomial-time Turing reductions? In other words, can each #P counting function be computed in deterministic polynomial time with adaptive access to exact yes-or-no comparisons on valid tree inputs?

## What the evidence establishes

- **Aghazadeh · 3 Nov 2026** · [Theorem 1, with the graph limitation in Section 9 on p. 20, p. 2](<https://arxiv.org/pdf/2610.38998v2#page=2>) — The specified-start comparison is #P-hard under polynomial-time Turing reductions on graphs of diameter two with a universal hub. Deleting the hub leaves a planar bipartite graph and each vertex other than the hub has degree at most five. The construction can query graphs containing triangles.
- **Feige & Zeitouni · 10 Sept 2009** · [Section 3.3, Theorem 3.4, p. 13](<https://arxiv.org/pdf/0909.2005v1#page=13>) — On arbitrary trees Feige and Zeitouni give a deterministic relative approximation for expected cover time from a supplied start with runtime polynomial in n/ε. The guarantee includes a slack parameter and leaves exact comparison at an arbitrary binary rational threshold open.
- **Aghazadeh · 3 Nov 2026** · [Theorem 3, with the counting-hierarchy containment in Appendix C on p. 23, p. 3](<https://arxiv.org/pdf/2610.38998v2#page=3>) — The general graph threshold language is in deterministic polynomial time with an NP^PP oracle. This upper bound also applies when inputs are restricted to trees.

This version takes the starting vertex as input. The walk stops on first coverage. The threshold can be arbitrarily close to the mean and the test must accept equality. The author asks about hardness on trees. The comparison here uses the reduction convention of Theorem 1.

## Source

Ryan Aghazadeh · [How Hard Is It to Compute Cover Time?](<https://arxiv.org/pdf/2610.38998v2#page=20>) · arXiv 2610.38998v2 · Section 9, Scope and further questions, with equation (1) and Theorem 1 on p. 2, p. 20.

[Original formulation · October 2026 preprint, p. 21](<https://arxiv.org/pdf/2610.38998v1#page=21>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-561) · [All questions](../../../README.md)

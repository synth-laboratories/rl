# Is a cycle as slow as any regular graph for parallel exploration?

FRL-064 · Revision 1 · Conjecture · Posed 16 Nov 2020 · [FrontierRL](https://frontierrltheory.com/questions/frl-064.html)

Markov chains › Parallel exploration · Independent uniform starts · Expected cover time

Several walkers start at random and explore in parallel. If every vertex has the same degree, can covering the graph take longer in order of growth than covering a ring?

## Formulation

On any connected simple undirected regular graph with n vertices, start k independent walkers uniformly, with 2 ≤ k ≤ n. Each waits with probability one half per round and otherwise moves to a uniform neighbor. Let τ be the first round by which their combined visits cover all vertices, counting the starting positions.

$$
\mathbb E\tau\le C(n/k)^2\log^2 k
$$

Is there a universal C valid for every graph and team size? Count elapsed rounds, with all k walkers moving in parallel.

## What the evidence establishes

- **Rivera et al. · 29 Dec 2022** · [Theorem 3.1, p. 7](<https://arxiv.org/pdf/2011.07893v3#page=7>) — For regular graphs the general upper bound has log² n in place of log² k.
- **Rivera et al. · 29 Dec 2022** · [Theorem 5.1, p. 29](<https://arxiv.org/pdf/2011.07893v3#page=29>) — Cycles attain the proposed order for the full range of team sizes.
- **Hermon & Sousi · 29 Oct 2025** · [Theorem 1.2, p. 2](<https://arxiv.org/pdf/2104.00665v3#page=2>) — A later result bounds the mean by a constant times ⌈t_cov/k⌉ for worst-start single-walk cover time t_cov. The proposed bound improves on this comparison for slowly growing teams on cycles.

For k at least a fixed positive power of n the logarithms already agree up to a constant. The gap concerns smaller teams.

## Source

Nicolás Rivera, Thomas Sauerwald, John Sylvester · [Multiple Random Walks on Graphs: Mixing Few to Cover Many](<https://arxiv.org/pdf/2011.07893v3#page=44>) · arXiv 2011.07893v3 · Section 6, p. 44.

[Original formulation · 2020 preprint, pp. 36–37](<https://arxiv.org/pdf/2011.07893v1#page=36>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-064) · [All questions](../../../README.md)

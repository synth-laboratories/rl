# How much faster can parallel walks cover a graph?

FRL-004 · Revision 1 · Conjecture · [FrontierRL](https://frontierrl.vercel.app/questions/frl-004.html)

Markov chains › Parallel cover time · Independent walks · Elapsed time

If more independent walkers start in stationarity, does cover time fall at least in inverse proportion, up to rounding and a universal factor?

## Formulation

Let P be a finite irreducible reversible transition matrix in discrete time. Start k independent chains with its stationary law. Write aₖ for the expected first time their combined visited set contains every state. Starting locations count at time zero.

$$
a_k\le C\left\lceil\frac{k'\,a_{k'}}{k}\right\rceil,\qquad 1\le k'<k
$$

Prove the inequality with one constant C for every such chain and every pair of positive integer walker counts, or exhibit a family that disproves it. The ceiling encloses the scaled expected time.

## What the evidence establishes

- **Hermon & Sousi · 29 Oct 2025** · [Theorem 1.2, p. 2](<https://arxiv.org/pdf/2104.00665v3#page=2>) — A bound using one walker’s worst-start cover time holds uniformly.
- **Hermon & Sousi · 29 Oct 2025** · [Theorem 1.6, p. 3](<https://arxiv.org/pdf/2104.00665v3#page=3>) — The matching scale is established in a regime controlled by the ratio of cover time to relaxation time.

The question compares arbitrary stationary teams. Replacing the smaller team by a worst-start walk can discard the gain from multiple starting locations.

## Source

Jonathan Hermon, Perla Sousi · [Covering a graph with independent walks](<https://arxiv.org/pdf/2104.00665v3#page=4>) · arXiv 2104.00665v3 · 2025 revision · Conjecture 1.9 · equation 1.2, p. 4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrl.vercel.app/results#frl-004) · [All questions](../../../README.md)

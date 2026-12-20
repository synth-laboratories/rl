# How much faster can a larger team of walks cover a chain?

FRL-004 · Revision 2 · Conjecture · Posed 29 Oct 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-004.html)

Markov chains › Parallel cover time · Independent walks · Elapsed time

If more independent walkers start in stationarity, does cover time fall at least in inverse proportion, up to rounding and a universal factor?

## Formulation

Let P be a finite irreducible reversible transition matrix in discrete time. Start k independent chains with its stationary law. Write aₖ for the expected first time their combined visited set contains every state. Starting locations count at time zero.

$$
a_k\le C\left\lceil\frac{k'\,a_{k'}}{k}\right\rceil,\qquad 1\le k'<k
$$

Is there a single constant C for every finite irreducible reversible chain and all positive integers k′ below k? The comparison measures elapsed time, with the ceiling applied after rescaling the smaller team’s expected time.

## What the evidence establishes

- **Hermon & Sousi · 29 Oct 2025** · [Theorem 1.2, p. 2](<https://arxiv.org/pdf/2104.00665v3#page=2>) — The expected elapsed time from independent stationary starts is at most C⌈t_cov/k⌉. Here t_cov is the largest mean cover time over starting states for one walk.
- **Hermon & Sousi · 29 Oct 2025** · [Theorem 1.6, p. 3](<https://arxiv.org/pdf/2104.00665v3#page=3>) — A matching lower bound holds when k ≤ c t_cov/t_rel. The relaxation time t_rel is 1/(1 − λ₂), using the second largest eigenvalue.

The question compares arbitrary stationary teams. Replacing the smaller team by a worst-start walk can discard the gain from multiple starting locations.

## Source

Jonathan Hermon, Perla Sousi · [Covering a graph with independent walks](<https://arxiv.org/pdf/2104.00665v3#page=4>) · arXiv 2104.00665v3 · 2025 revision · Conjecture 1.9 · equation 1.2, p. 4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-004) · [All questions](../../../README.md)

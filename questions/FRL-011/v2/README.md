# Can a fixed rollout length replace a fixed team size?

FRL-011 · Revision 2 · Conjecture · Posed 29 Oct 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-011.html)

Markov chains › Cover time · Fixed-length walks · Number of paths

Suppose k independent chains cover a state space in a known mean time. How many independent paths of that fixed length are needed to cover it?

## Formulation

Use a finite irreducible reversible Markov chain in discrete time. All starts are independent draws from stationarity. Let aₖ be the expected cover time of k simultaneous walks. For a nonnegative integer m, let τₘ count successive independent paths needed to cover all states, each observed from time zero through m.

$$
\mathbb E[\tau_{\lceil a_k\rceil}]\le Ck
$$

Is there a universal C such that, for every such chain and every positive integer k, the expected number of paths of duration ⌈aₖ⌉ needed to cover the chain is at most Ck? The starts count even when the rounded duration is zero.

## What the evidence establishes

- **Hermon & Sousi · 29 Oct 2025** · [Theorem 1.2, p. 2](<https://arxiv.org/pdf/2104.00665v3#page=2>) — From independent stationary starts the expected elapsed time is at most C⌈t_cov/k⌉, where t_cov is the largest single-walk mean cover time over starting states.
- **Hermon & Sousi · 29 Oct 2025** · [Conjecture 1.10, p. 4](<https://arxiv.org/pdf/2104.00665v3#page=4>) — The source separates three comparisons involving short paths. This question concerns its last display.

Time until coverage with a fixed team is random. Here path duration is fixed in advance and the number of independent paths is random.

## Source

Jonathan Hermon, Perla Sousi · [Covering a graph with independent walks](<https://arxiv.org/pdf/2104.00665v3#page=4>) · arXiv 2104.00665v3 · 2025 revision · Conjecture 1.10 · equation 1.6, p. 4.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-011) · [All questions](../../../README.md)

# Do parallel walks still speed up coverage without reversibility?

FRL-067 · Revision 1 · Open question · Posed 29 Oct 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-067.html)

Markov chains › Parallel state coverage · Nonreversible Markov chains · Expected elapsed steps

For reversible chains, the expected time for independent walkers to cover the state space is bounded by a constant times the rounded-up ratio of solo cover time to team size. Does this estimate, and the regime where it is sharp, extend to directional dynamics?

## Formulation

Use a finite irreducible discrete-time transition matrix P with at least two states and invariant law π. Allow periodic and nonreversible chains. Start k independent trajectories independently from π. Let a_k be their expected elapsed time to visit every state between them, counting initial states at time zero. Let t_cov be the largest expected cover time of one trajectory over its starting state. Let γ be the second-smallest singular value, counting multiplicity, of I − P in the inner product weighted by π. For real functions on states this inner product is the mean of their product under π.

$$
a_k\le C\left\lceil t_{\rm cov}/k\right\rceil\quad(\forall k\ge1),\qquad a_k\ge t_{\rm cov}/(Ck)\quad(1\le k\le c\,t_{\rm cov}\gamma)
$$

Do there exist universal positive constants c and C so that the upper bound holds for every positive integer k, and the lower bound holds up to the stated threshold, on every such chain? The first claim compares elapsed steps with a worst-start solo walk. The second identifies a range where that speedup is sharp.

## What the evidence establishes

- **Hermon & Sousi · 29 Oct 2025** · [Theorem 1.2, p. 2](<https://arxiv.org/pdf/2104.00665v3#page=2>) — For reversible chains, the stationary team achieves the ceiling upper bound for every worker count.
- **Hermon & Sousi · 29 Oct 2025** · [Theorem 1.6, p. 3](<https://arxiv.org/pdf/2104.00665v3#page=3>) — For reversible chains, the matching lower bound holds up to a constant times the one-walk cover time divided by the ordinary relaxation time.
- **Chatterjee · 4 Jan 2025** · [Definition 1.1 and Theorem 1.2 beginning on p. 2, p. 1](<https://arxiv.org/pdf/2310.10876v3#page=1>) — For general irreducible chains, the proposed singular gap governs mean-square convergence of empirical averages along a stationary trajectory.
- **Ding & Anantharam · 21 May 2026** · [Theorem 5.2, p. 27](<https://arxiv.org/pdf/2503.12859v2#page=27>) — A comparison with a symmetrized chain bounds the cover time of one nonreversible trajectory, with an extra factor controlled by chain asymmetry.

All walkers use the original kernel and begin independently in equilibrium. Replacing them with one periodically reset walk or changing the starting law changes the question.

## Source

Jonathan Hermon, Perla Sousi · [Covering a graph with independent walks](<https://arxiv.org/pdf/2104.00665v3#page=3>) · arXiv 2104.00665v3 · 2025 revision · Question 1.7, extensions of Theorems 1.2 and 1.6, p. 3.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-067) · [All questions](../../../README.md)

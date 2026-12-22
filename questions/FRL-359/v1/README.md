# Can a bandit attain square-root approximation regret on general matroids?

FRL-359 · Revision 1 · Open question · Posed 9 Nov 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-359.html)

Learning theory › Submodular bandit learning · Matroid constraints · Approximation regret

A learner repeatedly chooses compatible items whose combined benefit has diminishing returns. It only sees the total value each time. Can it learn at a square-root rate when compatibility follows an arbitrary matroid?

## Formulation

Let M=(V,I) be a known matroid of rank k on n elements, where k from 2 to n−1. The learner has an independence oracle for M. Before interaction, an oblivious adversary fixes T≥1 functions f_t:2^V→[0,1], each normalized by f_t(∅)=0, nondecreasing and submodular. In each round t the learner chooses an independent set S_t∈I before seeing f_t and receives its exact scalar value f_t(S_t). It may query the independence oracle, but obtains no further reward values. Let R_T^α=α max_{S∈I} Σ_t f_t(S)−E[Σ_t f_t(S_t)], with α=1−1/e and expectation over the learner’s randomness. An eligible randomized algorithm uses arithmetic time and independence-oracle calls polynomial in n,k,T.

$$
R_T^{1-1/e}\le \widetilde O(\mathrm{poly}(n,k)\sqrt T)
$$

Can the square-root horizon dependence established under a cardinality constraint be attained for every matroid at the same approximation factor, uniformly over all admissible reward sequences, with polynomial dependence on n and k and polylogarithmic factors in T? The source asks for the general-matroid extension. The polynomial dimension dependence is an explicit computational convention because no precise n,k rate is specified in that question.

## What the evidence establishes

- **Nikolaou & Terzi · 9 Nov 2026** · [Theorem 5, p. 11](<https://arxiv.org/pdf/2611.11808v1#page=11>) — For the uniform cardinality constraint, an exponential-weights algorithm attains order k√(nT log(n/k)) expected approximation regret for arbitrary normalized monotone submodular rewards.
- **Quinn & Aggarwal · 16 Dec 2026** · [Theorem 5.4, part 2, p. 26](<https://arxiv.org/pdf/2612.26992v1#page=26>) — For uniform matroids and monotone rewards, the December preprint gives the smaller of a T^(2/3) bound and a bound independent of T at factor 1−1/e. The same paper’s general-matroid theorem retains the T^(2/3) bound at this factor.
- **Wan & Zhang · 25 Aug 2026** · [Theorem 5.11, p. 21](<https://arxiv.org/pdf/2608.24627v1#page=21>) — An oracle-polynomial algorithm for a general matroid uses exactly one feasible value observation per round and attains order n^(1/3)k^(2/3)T^(2/3) up to logarithms at the same approximation factor.
- **Quinn & Aggarwal · 16 Dec 2026** · [Theorem 5.7, p. 29](<https://arxiv.org/pdf/2612.26992v1#page=29>) — For general matroids, feasible linearization attains order (nk²)^(1/3)T^(2/3) at this factor even with unbiased bounded noisy observations and unknown horizon. Exact observations are included.

The approximation factor is exactly 1−1/e and the reward feedback is a single selected feasible set per round. Extra evaluations of feasible or infeasible sets change the feedback model.

## Source

Iasonas Nikolaou, Evimaria Terzi · [Efficient Online Submodular Maximization with Bandit Feedback](<https://arxiv.org/pdf/2611.11808v1#page=12>) · arXiv 2611.11808v1 · Section 7, Limitations and Future Work, extension to general matroids, p. 12.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-359) · [All questions](../../../README.md)

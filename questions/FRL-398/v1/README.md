# How far ahead must a planner look to guarantee Blackwell optimality?

FRL-398 · Revision 1 · Open question · Posed 7 Oct 2026 · [FrontierRL](https://frontierrltheory.com/questions/frl-398.html)

Planning › Blackwell optimality · Deterministic MDP · Discount threshold

Even when moves are deterministic and rewards have only a few possible integer values, a small change in how the agent discounts the future can change which policy is exactly optimal. How severe can this sensitivity be as the number of states grows?

## Formulation

Fix an integer W≥1. Consider fully known deterministic infinite-horizon MDPs M with n states, finite action sets, and integer one-step rewards of absolute value at most W. For α in [0,1), let Π*α be the stationary deterministic policies maximizing expected α-discounted reward from every state. A policy is Blackwell optimal if it belongs to Π*α for all α sufficiently close to one. Define αBW(M) as the smallest threshold such that for every α strictly above it, Π*α is precisely the set of Blackwell-optimal policies. Let F_W(n) be the supremum of −log(1−αBW(M)) over this class of models. W stays fixed as n tends to infinity. Optimality is exact and the threshold must account for ties.

$$
F_W(n)=\sup_M\left[-\log(1-\alpha_{\mathrm{BW}}(M))\right]
$$

Determine the sharp growth rate of the logarithm of the effective horizon needed to guarantee Blackwell optimality by a discounted solve. For fixed W, known examples yield a lower bound of order (n log n)^(1/3) along infinitely many state counts. The uniform upper bound is O(√n log n). The supremum and discount-factor formulation are editorial. The source uses the equivalent interest rate (1−α)/α.

## What the evidence establishes

- **Allamigeon et al. · 7 Oct 2026** · [Theorems 4.10–4.11, p. 14](<https://arxiv.org/pdf/2610.10295v1#page=14>) — For every fixed positive integer reward bound, the authors construct deterministic MDPs with thresholds approaching one at stretched-exponential speed in the state count along an infinite sequence.
- **Allamigeon et al. · 7 Oct 2026** · [Corollary 5.20 and Theorem 5.22, p. 21](<https://arxiv.org/pdf/2610.10295v1#page=21>) — For fixed W, multiplicity and root-separation bounds give a uniform O(√n log n) upper bound on the logarithmic effective horizon, even in deterministic perfect-information two-player games.
- **Gaubert et al. · Dec 2025** · [Discussion following Theorem 1.5 and Table 1, p. 4](<https://papers.neurips.cc/paper_files/paper/2025/file/a86d17b6cd70366d56ab48d2a05a4df1-Paper-Conference.pdf#page=4>) — An earlier bounded-polynomial-multiplicity analysis already gave the O(√n log n) upper order in deterministic games with fixed rewards. Its conclusion calls for lower bounds on the threshold.
- **Grand-Clément & Petrik · Dec 2023** · [Theorem 4.4, p. 8](<https://proceedings.neurips.cc/paper_files/paper/2023/file/a4e720ce31ccd8ba747d8863e1580fa8-Paper-Conference.pdf#page=8>) — A general, input-size-dependent threshold bound makes exact Blackwell policy computation reducible to an ordinary discounted MDP solve for rational inputs.

Allowing genuinely stochastic transitions introduces a separate dependence on the denominator of the transition probabilities.

## Source

Xavier Allamigeon, Stéphane Gaubert, Julien Grand-Clément, Ricardo Katz · [Sharper bounds on the thresholds for sensitive and Blackwell optimality](<https://arxiv.org/pdf/2610.10295v1#page=14>) · arXiv 2610.10295v1 · Section 4.3.2, paragraph following Theorem 4.11, p. 14.

[Earlier general threshold direction · June 2025 preprint, p. 9](<https://arxiv.org/pdf/2506.18545v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-398) · [All questions](../../../README.md)

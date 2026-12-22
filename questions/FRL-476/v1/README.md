# Can a delayed-feedback bandit learn with only a few tracking slots?

FRL-476 · Revision 1 · Open question · Posed 25 Mar 2025 · [FrontierRL](https://frontierrltheory.com/questions/frl-476.html)

Exploration › Delayed bandit feedback · Hard tracking capacity · Expected external regret

A learner can often ignore many delayed observations and still achieve optimal regret. When pending feedback must be tracked until it arrives, does near-optimal regret remain possible even with fewer than logarithmically many tracking slots?

## Formulation

Take K≥2 actions, T≥3 rounds and capacity 1≤C≤⌊log T⌋. An oblivious adversary fixes losses ℓₜ∈[0,1]^K and integer delays 0≤dₜ≤T before play, with D=Σₜdₜ. The learner knows K,T,C and is told the current dₜ before choosing Iₜ. Once that choice is made it may irrevocably add t to its tracking set if it has fewer than C members. At the end of round t, every tracked s with s+dₛ=t delivers its index and chosen-action loss, then frees its slot; new admissions precede all same-round releases. Untracked losses are never delivered. Let R_T=E[Σₜℓₜ(Iₜ)]−minᵢΣₜℓₜ(i).

$$
R_T\le\widetilde O\!\left(\sqrt{KT+KD/C+D\log K}\right)
$$

Can one horizon-aware learner attain the displayed expected regret uniformly for all admissible loss and delay arrays and small capacities, without knowing D? The rate is the fixed-delay benchmark from Theorem 3.2 and Table 2, with logarithmic factors in K,T allowed. This is an editorial benchmark inside the authors’ broader request to determine the small-capacity minimax rate, selecting their clairvoyant non-preemptive bandit protocol. We ask for the upper rate, including parameter regimes where it may exceed T.

## What the evidence establishes

- **Ryabchenko et al. · 26 Jun 2025** · [Table 6, first row; Table 2 on p. 5 and Theorem 5.1 on p. 14, p. 15](<https://arxiv.org/pdf/2503.19856v2#page=15>) — The all-capacity upper bound includes a T^(1/(2C)) factor on the term proportional to K(D+T)/C inside the square root. For C≥3 log T the polynomial factor is bounded and the displayed benchmark follows up to logarithmic factors.
- **Ryabchenko et al. · 26 Jun 2025** · [Theorem 3.2 on p. 9, Fact D.1 on p. 30 and Theorem D.5 on p. 33, p. 4](<https://arxiv.org/pdf/2503.19856v2#page=4>) — With a known common delay d, the analysis gives the benchmark for C≥2 and a matching bandit lower bound in the regime K≤⌊CT/(d+1)⌋.
- **Ryabchenko et al. · 9 Nov 2026** · [Theorem 5.2, p. 9 Small capacities and Appendix G p. 25, p. 10](<https://arxiv.org/pdf/2606.11711v2#page=10>) — Later work gives a backlog-dependent bandit convex regret bound assuming C≥ln T+1, with an extension to non-preemptive scheduling. Its first-order discussion retains an open small-capacity question for arbitrary delays.
- **Xiang et al. · 17 Aug 2026** · [Theorem 6, p. 6](<https://arxiv.org/pdf/2608.16216v1#page=6>) — An August 2026 preprint improves dependence on total delay for one-point bandit convex optimization under a semi-clairvoyant preemptive capacity model. Its upper bound assumes C≥ln T+1.

A capacity constraint imposed only in expectation, or the ability to discard previously tracked rounds, changes the scheduling problem.

## Source

Alexander Ryabchenko, Idan Attias, Daniel M. Roy · [Capacity-Constrained Online Learning with Delays: Scheduling Frameworks and Regret Trade-offs](<https://arxiv.org/pdf/2503.19856v2#page=15>) · arXiv 2503.19856v2 · Section 6, small-capacity question; Table 2 on p. 5 and Table 6 on p. 15, p. 15.

[Original small-capacity question · March 2025 preprint, p. 14](<https://arxiv.org/pdf/2503.19856v1#page=14>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-476) · [All questions](../../../README.md)

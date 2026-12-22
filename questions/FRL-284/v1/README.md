# Can autonomous exploration avoid paying for branching near the discovery threshold?

FRL-284 · Revision 1 · Open question · Posed 21 Jun 2023 · [FrontierRL](https://frontierrltheory.com/questions/frl-284.html)

Exploration › Autonomous exploration · Resettable tabular MDP · Transition budget

An explorer has to find nearby goals while learning how to reach them. A stochastic transition can reveal several possible next states, including goals whose travel times are hard to distinguish from the discovery cutoff.

## Formulation

A reward-free MDP has countably many possible states, an unknown transition kernel, and A actions including a known one-step reset to s0. The learner starts at s0 and observes each successor state. Let V*(X,g) be the least expected number of steps from s0 to hit g under a deterministic stationary policy that resets outside X, with infinite expectation allowed. For r≥1, define S(r) by starting at X={s0} and repeatedly adding every goal satisfying V*(X,g)≤r. Set N=|S(L(1+ε))|, assume N is finite and leave it unknown to the learner. Given L≥1, ε in (0,1] and δ in (0,1), with probability at least 1−δ the learner must stop at transition count τ within the claimed budget and return S(L) ⊆ K ⊆ S(L(1+ε)). It must give a deterministic stationary policy for each g in K that resets outside K and reaches g from s0 in expected time at most (1+ε)V*(K,g).

$$
\tau\le\widetilde O\!\left(\frac{LNA}{\epsilon^2}+L^3N^3A\right).
$$

Can the leading inverse-square term for the full discovery and policy guarantee scale without the explicit branching multiplier when the discovery layers need not be identifiable? The displayed upper bound is an editorial rendering of the authors’ proposed linear dependence on N in the leading term, retaining the cubic term from Corollary 5.

## What the evidence establishes

- **Chen et al. · Jul 2023** · [Corollary 5, p. 8](<https://proceedings.mlr.press/v202/chen23z/chen23z.pdf#page=8>) — LAE gives the full output guarantee with a branching multiplier in the inverse-square term. This multiplier is the largest support size inside the expanded discovery set among rows starting in that set. Identifiable layers suffice to remove it from the rate.
- **Cai et al. · Jul 2022** · [Theorem 4.2, p. 8](<https://proceedings.mlr.press/v162/cai22a/cai22a.pdf#page=8>) — For the weaker guarantee of reaching each mandatory goal within L(1+ε) expected steps, the expected learning cost has a worst-case lower bound proportional to L times the smaller discovery-set size times A, divided by ε² and multiplied by log(1/δ).
- **Tarbouriech et al. · Dec 2020** · [Theorem 1, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2020/file/81e793dc8317a3dbc3534ed3f242c418-Paper.pdf#page=6>) — DisCo learns goal policies with additive hitting-time error. Its leading bound depends on the branching factor among states near the discovery threshold.
- **Cai et al. · Jul 2022** · [Theorem 3.1, p. 7](<https://proceedings.mlr.press/v162/cai22a/cai22a.pdf#page=7>) — VALAE has a leading bound linear in the size of the discovery set at radius 2L, and gives an additive hitting-cost error. The set at 2L can be exponentially larger than the set at L(1+ε).

There is already a bound without a branching multiplier when every goal outside the next exact layer takes more than L(1+ε) expected steps under policies restricted to the previous layer.

## Source

Liyu Chen, Andrea Tirinzoni, Alessandro Lazaric, Matteo Pirotta · [Layered State Discovery for Incremental Autonomous Exploration](<https://proceedings.mlr.press/v202/chen23z/chen23z.pdf#page=13>) · ICML 2023 · Appendix A.3, pp. 13–14, and Section 5, p. 13.

[Broader formulation · February 2023 preprint, p. 9](<https://arxiv.org/pdf/2302.03789v1#page=9>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-284) · [All questions](../../../README.md)

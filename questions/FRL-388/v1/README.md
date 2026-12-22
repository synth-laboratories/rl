# Can online goal-reaching learn with polylogarithmic planning effort?

FRL-388 · Revision 1 · Open question · Posed Dec 2021 · [FrontierRL](https://frontierrltheory.com/questions/frl-388.html)

Planning › Goal-reaching planning · Unknown shortest-path MDP · Regret and planning operations

An agent can learn to reach a goal at the optimal statistical regret rate without knowing how far away it is. Existing analyses charge substantial planning computation to achieve that flexibility.

## Formulation

Take an unknown finite stochastic shortest-path MDP with S non-goal states and A actions. Each action at a state draws a cost in [0,1] from an unknown fixed law and a next state from unknown transitions. Each of K episodes starts at s₀ and ends at an absorbing zero-cost goal. Assume some stationary deterministic policy hits the goal almost surely from every state. Let π* minimize expected total cost among proper policies from every state, using the selection by a vanishing positive lower floor on each expected cost described in the source. Let B* be its maximum expected total cost, normalized to at least one, and T* its maximum expected hitting time. Realized regret R_K is cumulative cost minus K times the optimal cost from s₀, and is infinite if an episode never finishes. K and confidence δ may be known.

$$
R_K\le\widetilde O(B_*\sqrt{SAK}+\operatorname{poly}(S,A,B_*,T_*)),\quad C_{\rm plan}\le\operatorname{poly}(S,A,B_*,T_*,\log(K/\delta))
$$

Is there a single learner that, given neither B* nor T*, guarantees both rates on the same event of probability at least 1−δ for every admitted MDP, K≥1 and δ∈(0,1)? The near-minimax leading regret term allows a polynomial additive term up to logarithms with universal exponents. The B* normalization is explicit for instances of very small cost. The source asks for logarithmic planning complexity and compares with an algorithm having squared logarithms in its planning bound. Count all arithmetic and comparisons for planning and policy updates, excluding ordinary interaction, empirical-count and cost bookkeeping, and policy lookups.

## What the evidence establishes

- **Tarbouriech et al. · Dec 2021** · [Remark 1, Corollary 6 (p. 9) and Theorem 9 (p. 10), p. 7](<https://proceedings.neurips.cc/paper/2021/file/367147f1755502d9bc6189f8e2c3005d-Paper.pdf#page=7>) — Parameter-free EB-SSP attains near-minimax regret for nonnegative costs. The proven planning-cost bound is near-linear in total interaction time, which can grow polynomially in K.
- **Cohen et al. · Dec 2021** · [Remark 5 and Section 3.1, p. 6](<https://proceedings.neurips.cc/paper_files/paper/2021/file/eeb69a3cb92300456b6a5f4162093851-Paper.pdf#page=6>) — A finite-horizon reduction has planning cost of order T* S³ A² times squared logarithms in K for known T* and B*. A separate adaptation removes knowledge of B* at additional K-independent expense. The hitting-time bound is still supplied.
- **Chen et al. · 10 Nov 2021** · [Theorem 5 and complexity discussion, Appendix A (p. 13), p. 10](<https://arxiv.org/pdf/2106.08377v2#page=10>) — Sparse value updates reduce the planning overhead to order B* S² A divided by the positive cost floor, up to logarithms. Under the zero-cost perturbation the complexity still depends polynomially on K.
- **Dann et al. · Feb 2023** · [Algorithm 4 and Theorem 11, p. 12](<https://proceedings.mlr.press/v201/dann23b/dann23b.pdf#page=12>) — For SSP with known costs, a simpler adaptive value-update algorithm attains the same sharp regret rate as with supplied B*. Its value estimates are updated at every interaction step.

The planning and regret guarantees may depend on the unknown optimal hitting time, but the learner receives no estimate of it. Horizon-independent regret and transition-sample bounds are different goals.

## Source

Jean Tarbouriech, Runlong Zhou, Simon S. Du, Matteo Pirotta, Michal Valko, Alessandro Lazaric · [Stochastic Shortest Path: Minimax, Parameter-Free and Towards Horizon-Free Regret](<https://proceedings.neurips.cc/paper/2021/file/367147f1755502d9bc6189f8e2c3005d-Paper.pdf#page=7>) · NeurIPS 2021 · Section 3, Remark 1 (Computational complexity), p. 7.

[Revised preprint · December 2021, p. 7](<https://arxiv.org/pdf/2104.11186v2#page=7>)

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-388) · [All questions](../../../README.md)

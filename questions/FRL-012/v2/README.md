# How hard is it to compete with fast goal-reaching policies?

FRL-012 · Revision 2 · Open question · Posed 10 Oct 2022 · [FrontierRL](https://frontierrltheory.com/questions/frl-012.html)

Planning › Stochastic shortest paths · Expected hitting-time cap · Samples

What sample lower bound applies when the policy used as a benchmark has a cap on its expected time to reach the goal?

## Formulation

Consider a finite stochastic shortest-path problem with an absorbing zero-cost goal, known costs between c_min and one elsewhere, and unknown transitions. A simulator gives independent samples at any state and action. Assume a proper stationary optimum with worst expected cost B⋆ ≥ 1 and worst expected hitting time T⋆. Let T̄ ≥ T⋆ be a supplied bound or infinity. Write T‡ = B⋆/c_min, infinite when c_min is zero. Fix 1 ≤ T ≤ T̄.

$$
V^{\widehat\pi}(s)\le V^{\star,T}(s)+\varepsilon\qquad(\forall s)
$$

Compare against stationary policies whose expected hitting time from every state is at most T. Write V⋆,ᵀ for their pointwise infimum cost and B⋆,ᵀ for its maximum over states. When min(T‡, T̄) is finite, what sample lower bound applies? With probability at least 1 − δ the learner must stop within budget and meet the displayed guarantee in every state.

## What the evidence establishes

- **Chen et al. · Feb 2023** · [Definitions 4–5 on pp. 7–8 and Theorem 6, p. 8](<https://proceedings.mlr.press/v201/chen23a/chen23a.pdf#page=8>) — With c_min = 0 and T̄ infinite, the lower bound scales as T (B⋆,ᵀ)² SA log(1/δ)/ε² on the parameter range of Theorem 6. This regime leaves both time bounds infinite.
- **Chen et al. · Feb 2023** · [Theorem 8, p. 10](<https://proceedings.mlr.press/v201/chen23a/chen23a.pdf#page=10>) — The leading sufficient budget is Õ(min(T‡, T) (B⋆,ᵀ)² SA/ε²). When T lies below the smallest attainable worst-state hitting time the theorem also treats infeasibility, with Õ(S²AT) samples.
- **Chen et al. · 10 Oct 2022** · [Discussion after Theorem 6, p. 8](<https://arxiv.org/pdf/2210.04946v1#page=8>) — The first version already singles out the missing lower bound when at least one of T‡ and T̄ is finite.

The returned policy can exceed the time cap. If there is no comparator, its cost is infinite. The ordinary optimality case leaves open what happens when the time cap binds.

## Source

Liyu Chen, Andrea Tirinzoni, Matteo Pirotta, Alessandro Lazaric · [Reaching Goals is Hard: Settling the Sample Complexity of the Stochastic Shortest Path](<https://proceedings.mlr.press/v201/chen23a/chen23a.pdf#page=8>) · ALT · PMLR 201 · §3.3 · following Theorem 6, p. 8.

[Question and source metadata](question.json) · [Evidence on FrontierRL](https://frontierrltheory.com/results#frl-012) · [All questions](../../../README.md)

# What is proved and what must be checked

The [manuscript](../manuscript.md) addresses the underestimate branch of [Mondal and Aggarwal’s question](https://arxiv.org/pdf/2305.02527v2#page=9). Keep the state and action counts, the diameter bound, the least true spillover bound and the supplied underestimate fixed. Start a fresh run at each horizon with confidence input \(1/T\). Regret uses everything **generated** in the run, even if it arrives later.

## Which planner?

* Section 10 gives the worst case over outputs allowed by Equation (7). An exactly average-optimal planner in its proposed model can lose \(T\) on a single two-state instance. The section also treats parameter classes that force all stationary deterministic policies to be irreducible.
* Section 9 gives matching upper and lower orders for the statewise residual and greedy rule of Appendix A. The upper bound holds for every choice of greedy ties. The lower family varies the reward gap with the horizon. The exponential transient in §6 varies the true spillover bound.
* Section 11 separates failure of a bounded planning problem from regret on well-defined executions. The convention with unbounded upper scores uses the displayed backup. If both endpoints must admit a reward in the unit interval, a planning call can fail.
* Sections 7–8 discuss the distinction between a fixed total-reward law and a fixed law for the timing of its installments. The proposed repairs in §8 are separate from the answer for the unchanged update.

The execution conventions in §1 matter. We use the current epoch for the attribution indicator, check the visit cap **before** the prospective action, and use the residual stopping criterion in Equation (14). We make no claim about a literal loop that terminates at initialization or an alternative that ends immediately on reaching a cap.

## Extent of machine checking

The [Lean file](../lean/Solution.lean) checks finite components. These include invariance of trigger and path weights under excursion reorderings, deterministic and moment bounds for the credit errors, update comparisons in the examples, normalized gain inequalities in §9, geometric leakage in §10, and the three logarithmic and square-root comparisons for §11. The certificate works with explicit hypotheses on finite sums, events and comparisons. It does not implement the entire stochastic process.

Human review must still check the identification of the update with the source, the conditioning argument for trigger excursions, the concentration and value-iteration arguments, the lower-bound trajectories, and the asymptotic conclusions. The finite numerical checks illustrate the inequalities. Neither those checks nor the component certificate verifies the complete regret theorem.

[Earlier work](literature.md) · [Worked exercise](../exercise.md)

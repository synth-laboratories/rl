# Can censored budget allocation attain logarithmic regret?

**Yes.** A rule that uses only the last completed block of observations achieves $O(\log T)$ expected regret. It knows the completion curves. The regret constant depends on the smallest reward mean. The rule needs neither that mean nor the horizon.

A task can get so little budget that it rarely reveals a reward. To protect against this, the learner doubles the block length at every step and enforces a shrinking minimum allocation. If the estimated optimum violates that minimum, the rule allocates uniformly for one block.

At block length $n$ the minimum alone gives squared estimation error of order $1/\sqrt n$. But the preceding estimate is poor with probability only $O(1/\sqrt n)$. On the remaining histories each completion probability is bounded below by a positive constant. Averaging these two cases gives a squared error of order $1/n$, enough to bound the next block’s expected regret by a constant after an initial period.

The logarithm cannot be removed uniformly. With two square-root completion curves and minimum mean $1/2$, even a learner observing all the rewards has a logarithmic worst-case lower bound.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)

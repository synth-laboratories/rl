# What the certificate establishes

The [question](../../../../questions/FRL-494/v1/) asks for a uniform high-probability guarantee. For each candidate nonnegative constant the certificate produces arbitrarily large budgets and a violation at confidence level one half. The expert is optimal, every reward lies in $[0,1]$ and the total return lies in $[0,1]$. The evidence concerns the conjecture following Theorem 6. The existing theorem uses a different bound.

## From the algorithm to finite recursions

[The model](../lean/Solution.lean#L13-L70) uses $4n$ live rooms and one dead state. The same index type names the specialists and the expert. A false action is safe. Rewards are first counted as units and the sum is divided by $8n$. The score divides by a further $4n$ for the uniform initial state. Thus one safe move pays $1/(8n)$. The transition and per-step reward are deterministic.

[Training](../lean/Solution.lean#L81-L168) takes a vector of $n$ demonstration rooms and a vector of $n$ queried states. This suffices because the expert repeats the safe action in its initial room throughout a demonstration. The pool excludes specialists contradicted by the demonstrations and by the prefix of earlier queries. [Weight normalization](../lean/Solution.lean#L181-L217) implements multiplication by a deterministic likelihood and proves that renormalization gives the next uniform pool. The proof allows every queried-state vector. This includes the vectors obtained by uniform time sampling on the prescribed rollouts.

[The value recursion](../lean/Solution.lean#L230-L307) uses the probability of a safe draw at the current state. Independence of future draws conditional on the chosen round gives the continuation with the unchanged pool. The expected reward at a dead state is zero. The output averages the pre-update values, matching a uniform choice of round at the start of deployment. Each bound holds for every training history. Therefore it holds with probability one under the specified training law.

[The comparison](../lean/Solution.lean#L320-L367) evaluates a single policy through a singleton pool, then averages those episode values using the same weights as the original algorithm. [The separation](../lean/Solution.lean#L380-L415) chooses a square sample size and uses an explicit logarithmic inequality. The state and policy counts grow with that sample size.

## Ten checks

[The public targets](../lean/Solution.lean#L418-L516) are in namespace FrontierRL.Warm494.Certificate.

| Check | Mathematical content |
| --- | --- |
| checkedInstance | Class size, distinct policies and a safe expert |
| checkedInitialization | Exact offline agreement filter |
| checkedLikelihood | Normalized initial mass, positive denominator and likelihood update on any pool containing the expert |
| checkedOnlineStep | Adding one queried state filters precisely the previous pool |
| checkedSurvivors | The expert and at least $2n$ alternatives remain |
| checkedStepValue | Safe probability, dead state, live recurrence and active-room bound |
| checkedRegret | Expert return one and output loss at least $1/4$ |
| checkedControl | Single-draw deployment loss at most $1/(4n)$ |
| checkedScale | Explicit contradiction scale at $n=k^2$ for $k>32C$ |
| checkedCounterexample | Every proposed nonnegative constant fails on arbitrarily large instances for all histories |

Lean verifies the displayed finite model, arithmetic and inequalities. The interpretation as a sampled process and the implication for a probability guarantee are mathematical arguments audited separately. The exact training curve, numerical table and matching worst-case bounds for block policies in Sections 3 to 6 of the [paper](../manuscript.md) are written results. Those results are outside the certificate.

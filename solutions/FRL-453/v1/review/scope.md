# What the two-state certificate establishes

The [archived question](../../../../questions/FRL-453/v1/) asks whether every allowed model admits exact fits and every sequence of those fits recovers the geometric future law. A single allowed model with a nonzero limiting error rules out the universal statement. Our instance has an exact fit at every step from every starting table.

## From the question to the formal instance

The [model and objective](../lean/Solution.lean#L21-L74) use two states, false for room zero and true for room one. A singleton action needs no extra index. The successor state is the entire next context, so the replay law and state reference law can both be represented by the same two probabilities. The transition matrix is strictly positive and those probabilities are stationary. The discount is one half.

The definition rowValue sums over every ordered pair, including equal pairs. Its first sum uses a transition draw followed by a reference draw. The second sum runs over the next state and both reference draws. The old probability and the new log probability have exactly the same candidate arguments. The factor two is the list size. The objective value averages these rows with the stationary weights. The predicate fits quantifies over all real tables and compares objective values globally.

The recursion step with index zero is one transition. At index $n$ it gives the distribution after $n+1$ transitions, and the geometric weight is $(1/2)^{n+1}$. The [power and infinite-sum argument](../lean/Solution.lean#L281-L311) proves the distribution used in the comparison. The error takes a maximum over the two row sums of absolute differences. Total variation would be half the reported value.

## Ten formal checks

The [target declarations](../lean/Solution.lean#L447-L510) belong to the namespace FrontierRL.Contrast453.Certificate.

| Check | Mathematical content |
| --- | --- |
| checkedStationary | Positive normalized rows, full-support reference law and stationarity |
| checkedExpectation | The difference of any two conditional objectives equals a positive mass times the difference of their binary log scores |
| checkedOptimum | Global maximization is equivalent to the two mixed-pair probabilities matching the affine backup |
| checkedExistence | Every initial table extends to an infinite sequence of exact fits |
| checkedLaw | Each geometric series sums to the stated future probability |
| checkedFixed | A particular finite table fits itself and gives the stated forecasts and error |
| checkedCounterexample | A sequence has error $2/99$ at every iteration and fails to converge to zero error |
| checkedQuantitative | At step $n$ each mixed-pair score is within $(8/15)^n$ of its fixed point |
| checkedLimits | Every sequence of exact fits converges in every normalized probability coordinate |
| checkedError | For every such sequence the maximum row error tends to $2/99$ |

The formal rate uses that initial probability differences are at most one. The [paper](../manuscript.md) also writes the sharper factor with the initial distance displayed. Logit offsets are unconstrained and need not converge. The limit is a statement about the represented distribution.

## Written scope

Sections 4–7 of the paper treat larger candidate sets. They prove existence of the fits, a general large-$N$ expansion and, for the example, convergence to a biased law at every finite list size. Those extensions are written mathematics. The certificate alone already answers the archived question with $N=2$.

The original authors' modified recursion uses exact normalizers. Under that change the occupancy Bellman equation gives the correct limit. Our example retains the random denominator inside the expectation. It addresses the exact tabular population version of their convergence question, with frozen old weights. It does not determine the training behavior of a neural critic, a target network, a stochastic optimizer or a different method of drawing negatives.

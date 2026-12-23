# Are complete return cycles enough for optimal variance estimation?

**Yes.** Measure the time to reach a chosen state from the worst starting point, including a return when starting there. If that expected time is at most $h$, the best possible worst-case mean squared error after $n$ transitions has order
$$
h^2\min(1,h/n).
$$
Keeping only complete trips between visits, and estimating the mean and variance from those same trips, attains this order. The rule needs no value for $h$.

The number of completed trips depends on their lengths. To bound the error, temporarily include the next trip even if it finishes after the deadline. Whether it starts by the deadline is known before its length is drawn. That restores a second-moment calculation. One can then remove this extra trip and bound the chance that the complete trips occupy too little of the record.

A two-state chain shows why the error scales as $h^3/n$ for long records. Slow switching leaves few informative flips, and a small error in the flip rate has a large effect on the variance.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)

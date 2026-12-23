# What the proof establishes · FRL-568

The learner knows the horizon $T\ge 2$ and the batch limit $1\le B\le T$ and controls batch lengths. It sees individual outcomes at the end of each batch. The proof uses the sum of inverse positive gaps of all arms, permits multiple optimal arms and covers $K>T$. A tie with the optimum contributes zero in the Lean expression because the real inverse of zero is defined to be zero there.

## Checked argument

The formal plan recursively maintains active arms and cumulative pull counts. It never runs out of arms. Its final number of pulls is at least the horizon, and no arm passes its last target. Under the simultaneous prefix event an arm with the best retained mean survives. For each retained arm, the squared gap to that mean times its planned count is at most $34(T/\log T)^{1/B}\log T$.

For each retained arm the proof starts from an independent sequence of measurable bounded draws with a common mean. It derives the two tails by Hoeffding's inequality and adds the probabilities over all prefixes through $T$. If the retained subset contains an optimum, these gaps are the original gaps. If it misses all optima, the original inverse-gap sum is at least $T$ and the trivial horizon bound suffices. The final inequality with constant 36 applies to any measurable counts dominated by the plan and summing to $T$.

## Written argument

The manuscript gives the chronological implementation that uses no current-batch feedback, couples it to the extended plan, and proves its counts satisfy those conditions. Lean does not encode a separate interaction protocol or prove that a general count vector can be executed without looking ahead. Only the specified rule needs to be implementable. The conversion between expected reward shortfall and expected total gap uses independence of the new draws from earlier decisions.

The main [Lean declaration](../lean/Solution.lean) is `FrontierRL.Grid568.adaptive_regret`. The [verification record](verification.json) covers 27 target declarations. Human mathematical review remains pending.

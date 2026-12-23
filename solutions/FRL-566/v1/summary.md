# Can five feedback batches force a regret penalty with exponent 7/4?

**Yes.** When feedback times are imposed, the best arm can stay hidden until the last large batch has already been allocated. Even a learner told the schedule and the unordered list of means cannot avoid this on every labeling.

Let $\alpha$ be the maximum of the first batch length and each later length divided by the total number of earlier pulls. Let $D$ be the sum of the reciprocals of the positive gaps. For arbitrarily large $\alpha$ there are five-batch schedules with at most $\alpha^2$ arms forcing expected regret at least a universal constant times $\alpha^{7/4}D$ on some Bernoulli instance for each learner.

The construction has several groups of nearly optimal arms. In a comparison experiment we lower the best arm’s mean to that of a group. Its label then becomes exchangeable with all labels in that group. The number of samples seen before the next decision limits how much restoring part of its advantage can change the decision.

With $2k+1$ batches and at most $\alpha^k$ arms, the constructed schedule forces the power $2-2^{-k}$. A choice of $k$ growing as $\log\log\alpha$ gives a quadratic lower bound up to a universal constant. This leaves open the necessity of the logarithm in the known upper bound.

[Full argument](manuscript.md) · [What Lean checks](review/scope.md) · [Earlier work](review/literature.md) · [Exercise](exercise.md)

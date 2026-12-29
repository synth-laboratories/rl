# FRL-632 · Safe exploration with two stored policies

How can a learner try an action whose cost it cannot yet predict? Suppose a safe action costs nothing, a new action costs at most $3/4$ in expectation and the budget is $1/2$. The learner can take the new action with probability $2/3$. This keeps expected cost within budget. The realized cost on any single trial could still be too high.

The [proposed solution](manuscript.md) makes this idea work for policies that act over an entire episode. The learner starts with a policy known to be strictly safe. It does **not** know its cost or its safety margin $\zeta$. It learns a lower bound on that margin by running the safe policy. This preliminary step has a precedent in [Liu et al., Appendix E](https://arxiv.org/pdf/2106.02684v1#page=24).

The harder part is to avoid having to play a low-reward baseline forever. The learner puts a price on cost and saves up to two policies. Each comes with a reward guarantee and a conservative estimate of cost. When the learner tries a new policy, a saved policy can offset the cost **in the same episode’s policy distribution**. The reward guarantee controls what this compensation costs. Only trials that actually train the new policy count toward its learning curve.

For a fixed finite problem the proposed regret grows as $\sqrt K$ up to logarithms, with $K$ episodes. On the same high-probability event, **every policy has expected cost at most the budget**. There is no cancellation across episodes. The algorithm stores $O(SAH)$ scalar entries and learns no transition model.

* The simpler construction draws a private coin at the start and remembers one bit.
* With a Markov baseline, a second construction makes every decision from the time, current state and fresh randomness. It learns how often each policy would visit each state. This costs a larger factor in the state count and horizon.
* A lower bound shows why a small margin can be expensive. With the horizon fixed, the leading inverse-margin penalty cannot in general be removed.

The [exercise](exercise.md) shows how forgetting the coin can make a safe policy unsafe. The [scope review](review/scope.md) separates the finite Lean theorems from the statistical analysis. The [literature comparison](review/literature.md) distinguishes the question from prior guarantees. The best dependence on the horizon remains open. Human review and priority are pending.

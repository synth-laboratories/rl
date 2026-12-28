# Can noisy imitation avoid a cost for each candidate policy?

**Yes, for finite or countable state and action spaces.** Given the known noise law and the overlap condition in the question, the required episodes grow with the logarithm of the number of candidates. The learner can deploy a single policy from the class.

[Lee, Gil and Kang](https://arxiv.org/pdf/2612.38141v1#page=7) proved the rate for a rule that randomly selects a policy each episode. That selection can correlate actions across time. A Markov learner on the original states may have no way to remember the selection.

We use their training rule. At the end, choose the candidate with the highest weight and keep it. The [argument](manuscript.md) shows that every such candidate works with high probability at every training duration. The same training data suffice, and the learner needs no new demonstration or transition model.

[What was known](review/literature.md) · [What Lean checks](review/scope.md) · [Exercise](exercise.md)

Human technical review is pending. Priority is unestablished.

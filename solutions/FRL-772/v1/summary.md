# FRL-772 · How much can a world model forget?

**No.** Two models can agree on the best action and its value at every state, yet disagree sharply about how often an agent will learn from a mistake.

There is a stronger failure when some approximation is allowed. Consider four actions and just one step. Two actions are always inferior. Predicting their rewards accurately consumes the entire information budget. Every best compression then recommends an action using a signal that can be almost unrelated to what the agent observes. No choice among the best compressors avoids this problem.

In the exact two-state example the agent must guess a bit on its second step, but only if it visits one particular state. The best possible reward is the same everywhere. A compressed model can therefore retain all optimal action values while changing the visit probability. It can predict a large loss on almost every episode even though the real process rarely reveals the bit. It can also err in the opposite direction. The [paper](manuscript.md) gives numerical counterexamples to a published regret comparison and derives a replacement bound on actual regret. Even with a well-chosen compression, the number of actions matters.

**How many policies should we test?** With the environment in hand, a designer can use one randomized policy per action. The designer first chooses a baseline that acts optimally. Each further test occasionally tries alternatives, using smaller probabilities for larger losses. This keeps the test informative across states with very different stakes. Fewer tests can leave an alternative completely mispriced.

Before seeing the environment, the same number of tests can be far too small. In a long chain, all but one action sequence may miss the reward. Exact values, noisy values and the ability to select the next test after seeing earlier answers give different guarantees.

[Scope and Lean coverage](review/scope.md) · [Prior results](review/literature.md) · [Exercise](exercise.md)

Human technical review is pending. Priority is unestablished.

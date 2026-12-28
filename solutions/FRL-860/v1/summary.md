# What if DUCRL2 underestimates delayed reward?

A policy can lose the full horizon under the paper’s average-reward requirement alone. The extended value iteration described in its appendix satisfies a stronger condition. For that rule, the worst-case expected regret grows as \(\sqrt{T\log T}\) for fixed parameters and at least two actions. Both answers use the paper’s confidence setting of \(1/T\).

The difference appears even with immediate feedback. Imagine two rooms. The agent starts in the empty room. The other pays one per step. A model that predicts even a tiny chance of reaching the paying room by waiting forever makes waiting look optimal in the long-run average. In reality the agent must move. A state-by-state check on the value updates rules out this justification for waiting.

Delayed feedback adds a different risk. An action can receive too little credit because its rewards arrive while another action is in use. A one-state example keeps the better action out of favor for a time exponential in the true bound on delayed rewards. The asymptotic rate fixes that bound before taking the horizon large. The example varies it.

The [manuscript](manuscript.md) gives both proofs and an example where a bounded confidence set becomes empty. In that case the algorithm lacks a next action. The [exercise](exercise.md) explains how normalizing a value function controls regret even when the optimistic scores exceed one.

[Prior work](review/literature.md) · [Formal scope and conventions](review/scope.md)

Human review is pending. No priority claim is made.

# What the proof establishes · FRL-523

The formal model uses a finite set of fixed rewards with at least one strictly inferior component and a global solution of the specified flow. The written argument supplies global existence and uniqueness. The small-offset time prediction is a separate written corollary. The submission concerns exact continuous gradients only.

The main [Lean declaration](../lean/Solution.lean) is `FrontierRL.Mixture523.fullSplit`. The verification record covers 7 target declarations. The correspondence between the formal definitions and the original model remains open to human review.

| Obligation | Check |
| --- | --- |
| No privilege for an initially favored suboptimal action | The selection compares initial logits only within the reward maximizers. The offsets of other actions can be negative. |
| All finite initial logits, all time | The written softmax derivative, bounded speed and continuation argument identify the actual gradient trajectory with a Flow. Lean assumes continuity on the closed half-line and the ODE on its interior. No limit or global boundedness assumption is made. |
| Ties and a strictly worse action | The nonconstant hypothesis suffices. Removing it breaks the conclusion. The formal finite type may also have one optimum. |
| Avoid division by an asymptotically vanishing quantity | Every division by $v_i$ is at finite time. The normalized denominator tends to $k\ge1$. |
| Does the new time variable cover all positive times? | Lean defines it by a reciprocal difference with any strictly worse action. Its derivative is $1/Z$. The unboundedness argument survives arbitrarily negative initial offsets. |
| Counterexample attempt | Take one best pair, give the inferior action a huge positive logit, and let the pair differ by an arbitrarily small amount. This delays selection. It cannot keep $q$ bounded for a fixed finite start. Common shifts rescale every reciprocal by the same factor and leave all weights unchanged. |

The terminal declarations fullSplit and clockLimit check the limiting allocation, reciprocal limits and unbounded clock. The file also computes the exact partial derivatives of the logit objective, identifies the ODE with the Euclidean gradient flow and proves the leading coefficients of the reward error and each inferior action. For each losing optimizer, the terminal target tie_rate proves convergence of $t^m w_i^{k+m}$ to an explicit strictly positive constant. The fractional-power version is its positive root. ODE existence, uniqueness, the scalar inversion recipe, and the interpretation for a new evaluation score remain written steps. The three-component crossing-time calculation is also a written consequence. It varies the initial condition, whereas the formal rate statements fix the initial condition.

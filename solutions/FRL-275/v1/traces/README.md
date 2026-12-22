# Research record

[Milestones and hashes](research.json) · [Provenance](../provenance.json) · [Scope](../review/scope.md) · [Prior work](../review/literature.md) · [Replay](../../../../VERIFICATION.md)

The same project selected the question and developed this submission. The investigation was unblinded. The records identify the released artifacts, their authorship and their review boundaries. Internal drafts, model transcripts and exact inference usage are excluded.

## From the question to a testable prediction

A command can occur during an episode without ever being assigned at reset. Our construction gives the learner a second way to create training examples for this command. A failed attempt at another goal sometimes achieves the first goal by chance. We tracked how those examples affect the policy as the agent learns a route that avoids the command.

We derived the exact all-segment population update and checked its correspondence with the tabular model. We then asked when the problem first appears and how much direct training on that command prevents it. The [manuscript](../manuscript.md) derives both answers. A quantitative forecast of rare events in a finite batch would require an additional sampling model.

## Review and replay

The research and formalization used GPT-6.3 Astra and GPT-6.2 Sol. Model reviews considered the written argument, the fit to the [archived question](../../../../questions/FRL-275/v1/), related literature, the Lean statements and the exposition. An isolated replay reconstructed the source and checked all 14 declarations with the pinned Lean compiler and shared dependencies. The [report](../review/verification.json) records the axiom output. Human technical review and priority assessment remain open.

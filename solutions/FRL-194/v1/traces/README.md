# Research record

[Milestones and hashes](research.json) · [Provenance](../provenance.json) · [Scope](../review/scope.md) · [Prior work](../review/literature.md) · [Replay](../../../../VERIFICATION.md)

The project selected the question and developed this submission. The investigation was unblinded. The records identify the released artifacts, their authorship and their review boundaries. Internal drafts, model transcripts and exact inference usage are excluded.

## From a single update to a cycle

An example in the source paper lowers value after one update. A negative answer about convergence needs a failure that persists indefinitely. We studied restrictions on the greedy labels that could recur and looked for a cycle where an action wins once in every three phases. The construction separates closing the logit path from finding a single environment with the required exact policy evaluations.

The [manuscript](../manuscript.md) explains how to recover a fixed transition law from six profiles of future values and how to make every optimal action unique while preserving the greedy choices. It includes separate written arguments giving sufficient conditions for convergence.

## Review and replay

The research and formalization used GPT-6.3 Astra and GPT-6.2 Sol. Model reviews addressed the fit to the [archived question](../../../../questions/FRL-194/v1/), prior work, formal statements, mathematical arguments and teaching material. A separate model session reconstructed the Lean source from eleven components and checked all ten declarations with the pinned compiler and shared dependencies. The [report](../review/verification.json) records the axiom output. The supplemental convergence results are outside the formal certificate. Human review and priority assessment remain open.

# Research record

[Milestones and hashes](research.json) · [Provenance](../provenance.json) · [Scope](../review/scope.md) · [Prior work](../review/literature.md) · [Replay](../../../../VERIFICATION.md)

FrontierRL selected this question and developed the submission with access to the literature. The record describes the released materials, authorship and review limits. Internal drafts and transcripts remain private.

## Separating the immediate move from its continuation

The [frozen question](../../../../questions/FRL-499/v1/) asks for the change in average return after one update. Ji, Tan and Eysenbach described a related route-selection failure. An earlier review of Kerl also reported numerical evidence. The [prior-work comparison](../review/literature.md) records that evidence and related results on mixtures of policies.

In a two-state model the posterior changes how often the controller expects to come back after moving away. A search over rational transition probabilities suggested a reversal at long horizons. The [paper](../manuscript.md) uses simple fractions to compute the change exactly, gives conditions for the reversal, and bounds its severity.

The [certificate](../lean/Solution.lean) reconstructs the discounted probabilities, the posterior and the greedy choices. It also holds the weights constant across actions as a control. The [exercise](../exercise.md) changes the proportions of commands in replay while holding the test distribution fixed.

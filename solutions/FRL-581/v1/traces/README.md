# Research record · FRL-581

[Question, revision 1](../../../../questions/FRL-581/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Mark each visit to the specified state, including one at time zero if present. The cycle owns the reward at its left endpoint, with the right endpoint left for the next cycle. For a finite-record bound distinguish the random sums over completed trips from the predictable sums over all trips that start.

For the lower bound compare the same two chains for both risks. The factor of two between the sum and the maximum explains the constants in the theorem and the Lean file.

The source question predates this edition. We prepared the catalogue entry and this proposed answer together. The archive records the question first so that the submission has a fixed statement.

OpenAI Codex produced the argument, Lean source and exposition. The precise solver variant, sampler and inference consumption were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and the formal declarations. The replays used the same local compiler and mathlib. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

# Research record · FRL-567

[Question, revision 1](../../../../questions/FRL-567/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

The main question is whether a logarithmic bound is possible for the class. A rule is allowed to know the horizon but can ignore it. Verify the allocation using only quantities available before each block. The deterministic floor applies on every history. The fixed interior lower bound applies only on good histories after the startup period.

For the lower bound, using a well-informed learner simplifies the observation law. A learner with all rewards can simulate the observations of a learner who sees only completed tasks. For a fixed horizon the hard value of the unknown mean can depend on the learner.

We prepared the question and the proposed answer for the same edition. The source paper predates both. The archive records the question first so the submission can cite a fixed revision.

OpenAI Codex produced the argument, Lean source and exposition. The precise solver variant, sampler and inference consumption were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and the formal declarations. The replays used the same local compiler and mathlib. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

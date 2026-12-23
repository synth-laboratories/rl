# Research record · FRL-568

[Question, revision 1](../../../../questions/FRL-568/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Check that rounding applies to cumulative sample targets and that every survivor has the previous target before a full stage. The final list is truncated in a fixed order using only the remaining budget. A simultaneous event over prefixes avoids treating a sample size selected by elimination as deterministic.

The proof for many arms retains at most $T$ arms. If this removes all optimal arms, the inverse-gap sum of the omitted-optimum instance is already large enough to control the horizon. There is no extra logarithm in the original number of arms.

We prepared the question and the proposed answer for the same edition. The source paper predates both. The archive records the question first so the submission can cite a fixed revision.

OpenAI Codex produced the argument, Lean source and exposition. The precise solver variant, sampler and inference consumption were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and the formal declarations. The replays used the same local compiler and mathlib. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

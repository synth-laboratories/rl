# Research record · FRL-566

[Question, revision 1](../../../../questions/FRL-566/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

First check the event definition at each comparison. All actions of batch $k+i+1$ are already fixed when its first reward is revealed. The previous cap limits how many observations of the marked arm can affect the event. Next check that each loss of probability is charged only once per group. The constant in the final survival bound is independent of the number of groups.

The five-batch statement is the archived question. The same argument, with a growing number of groups and a different arm budget, supplies the quadratic extension. The extra logarithm in the upper bound and the best schedule for an adaptive learner remain separate issues.

We prepared the question and the proposed answer for the same edition. The source paper predates both. The archive records the question first so the submission can cite a fixed revision.

OpenAI Codex produced the argument, Lean source and exposition. The precise solver variant, sampler and inference consumption were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and the formal declarations. The replays used the same local compiler and mathlib. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

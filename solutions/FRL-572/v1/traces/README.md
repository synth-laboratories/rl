# Research record · FRL-572

[Question, revision 1](../../../../questions/FRL-572/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Start with an arm absent from the initial list. The first consecutive pull has mean report zero. By the nth repetition, the squared change in mean scales as the square of the number of preceding repetitions divided by the square of the window length. Adding this information gives cubic growth until the window fills.

For the lower bound, freeze the probability space under the null model and stop before exceeding the pull cap. The likelihood ratio includes the last allowed observation. For the upper bound, the multiplier in each consecutive block has a predictable lower bound. The comparisons use fresh noise and the gap scale is known. The loss always uses the underlying arm means.

We prepared the question and the proposed answer for the same edition. The source paper predates both. The archive records the question first so the submission can cite a fixed revision.

OpenAI Codex produced the argument, Lean source and exposition. The precise solver variant, sampler and inference consumption were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and the formal declarations. The replays used the same local compiler and mathlib. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

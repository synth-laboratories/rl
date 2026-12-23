# Research record · FRL-571

[Question, revision 1](../../../../questions/FRL-571/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Check how the logging policy conditions on the six early rewards. On a balanced history the two hidden contexts have equal weight, so playing the query more often there cannot separate the two models. On other histories a biased walk makes visiting the query rare. The target policy visits frequently even on the informative histories.

The proof of triple coverage uses a joint event including the first reward and whichever early rewards were selected. Permute the block before applying the formal lemma. The query depends on the first reward, even when the tuple omits it. The experiment with an unlimited log can still distinguish the models at each fixed horizon. The obstruction concerns sample size.

We prepared the question and the proposed answer for the same edition. The source paper predates both. The archive records the question first so the submission can cite a fixed revision.

OpenAI Codex produced the argument, Lean source and exposition. The precise solver variant, sampler and inference consumption were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and the formal declarations. The replays used the same local compiler and mathlib. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

# Research record · FRL-476

[Question, revision 1](../../../../questions/FRL-476/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

The first proof uses one slot and a known horizon. The second keeps its proposal rule across budget changes, separates slots and bounds the cost of conditioning on admission. The most important correspondence checks are the release order, what the policy knows about its own pending actions and the comparison with a fixed arm. The two proofs are included together for those checks.

OpenAI Codex produced the argument, Lean source and exposition. The precise solver variant, sampler and inference consumption were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and replay. The same local compiler and mathlib build were used for the independent replay. These checks establish reproducibility of the listed declarations. Human mathematical review, reader confirmation and priority assessment remain pending.

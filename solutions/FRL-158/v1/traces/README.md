# Research record · FRL-158

[Question, revision 1](../../../../questions/FRL-158/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

The question asks for fixed-start cover times. The first proof balances the number of vertices by varying the length and fan on the remote side. The second uses an excursion identity of Si and keeps all degree counts fixed. Review concentrated on the term with no remote targets, the forced first move, and the specified full-graph degrees at the boundary of each visible neighborhood.

OpenAI Codex produced the argument, Lean source and exposition. The precise solver variant, sampler and inference consumption were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and replay. The same local compiler and mathlib build were used for the independent replay. These checks establish reproducibility of the listed declarations. Human mathematical review, reader confirmation and priority assessment remain pending.

# Research record · FRL-523

[Question, revision 1](../../../../questions/FRL-523/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

The source supplies the reciprocal differences and amplification. The product of the reciprocals determines the endpoints and the weight limits. Reparametrizing the flow also gives timing predictions. The key checks concern the case where several optimal logits start equal and the distinction between a fixed-start rate and a limit over initializations. The three-action integral is a written calculation beyond the checked targets.

OpenAI Codex produced the argument, Lean source and exposition. The precise solver variant, sampler and inference consumption were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and replay. The same local compiler and mathlib build were used for the independent replay. These checks establish reproducibility of the listed declarations. Human mathematical review, reader confirmation and priority assessment remain pending.

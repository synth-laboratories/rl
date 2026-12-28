# Research record · FRL-844

[Question, revision 1](../../../../questions/FRL-844/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

When correlation stays nonnegative, optimizing against the two endpoints with an efficient tie rule suffices. When the interval crosses zero, one active correlation can lie inside it. The manuscript constructs the minimax policy in both cases.

Lean checks the scalar endpoint and crossing arguments, a sharp signed example, finite collision identities and auxiliary bounds. The manuscript derives the occupancy reductions and the separate gradient estimator under simulator access.

The comparison minimizes each policy's own hidden reward at the specified correlation. The review checked admissibility, sign reflection, the policy choice at the crossing, reference-policy restarts and the estimator's pointwise cost and variance. Earlier methods for uncertain utilities and approximate gradient estimation are credited.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.

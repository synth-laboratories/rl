# Research record · FRL-630

[Question, revision 1](../../../../questions/FRL-630/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

The proposed update uses two vectors, rounds to an integer grid and never restarts. A separate packing argument bounds the bits needed to describe a usable policy.

Lean checks finite sampling, normalization, progress and game comparisons. The probability bounds and asymptotic memory results use the manuscript.

Zhang’s matrix-game result already implies the rate by a sampling reduction. Human review and priority remain pending.

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission. Human technical review is pending. We make no priority claim.

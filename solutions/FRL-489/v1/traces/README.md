# Research record · FRL-489

[Question, revision 1](../../../../questions/FRL-489/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

For a known pool of at most n occurrences, a randomized learner makes at most 5√(dn) expected mistakes at VC dimension d. For d at least two, fixed targets can force deterministic learners to pay an extra factor of order √log(en/d). The paper also determines the worst-case confidence dependence.

Lean verifies the trace count, the adaptive expected bound, an explicit confidence bound, and the transcript and truncated-cost arguments for unseen positive sets. The manuscript proves the full matching table, including the VC dimension one case.

The reviews tested interleaved groups, the weighted tree, the range construction and the confidence quantifiers. The classical finite-class result already supplies the order of the expected upper bound with a fixed example order.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.

# Research record · FRL-842

[Question, revision 1](../../../../questions/FRL-842/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

An exact list of safety tests can be exponentially long even with two actions. Deciding safety is coNP-complete. Hardness persists with uniform training coverage, deterministic transitions and fixed error thresholds.

Lean checks Bellman repair, the binary obstruction, the finite graph equivalence, margin estimates and separation inequalities. The manuscript proves the counting bounds, reductions, search results and formulation lower bounds. The approximate LP and SDP consequence relies on a cited preprint.

The reviews checked the distinction between an arbitrary violated inequality and a certified row, the behavior policy generating uniform data, the promise gap, and the separate lower bounds for formulations with auxiliary variables. The true reward table is rational. The extension to entropy-regularized training remains separate.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.

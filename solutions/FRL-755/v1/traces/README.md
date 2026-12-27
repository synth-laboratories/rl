# Research record · FRL-755

[Question, revision 1](../../../../questions/FRL-755/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

No. On 146 alternatives, two ways to group one list of votes force different collective rankings. Requiring only that a strict majority’s first choice wins allows a polynomial-time rule that preserves unanimity and pooling.

Lean checks the finite collision and contradiction for rules on lists of linear weights, plus the main properties of the first-place rule. The paper lifts ranking rules to this model and explains the running time.

The comparison uses strict rankings, a feasible majority on every pair, and equal complete outputs for pooling. Review separated the first-place condition, checked the bound of 273 votes and made the representation by regular linear weights explicit.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.

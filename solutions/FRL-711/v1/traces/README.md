# Research record · FRL-711

[Question, revision 1](../../../../questions/FRL-711/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

The manuscript gives a dimension-only arithmetic bound for exact planning with total-variation and box uncertainty, even with different norms and radii by row. It fixes one unknown payment, certifies state comparisons and recovers the payment by scalar search.

Lean proves the row reductions, finite comparison bound, optimality and payment tests, plus matrix and logarithmic search lemmas. The manuscript combines them with published LP pricing and compression results and supplies the resource analysis.

The proof uses a destination available to every row. Both referees checked the full-simplex condition, the treatment of unseen minors and the separation between bit complexity and arithmetic cost. Arbitrary restrictions on successor sets are outside the result.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.

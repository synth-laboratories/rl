# Research record · FRL-598

[Question, revision 1](../../../../questions/FRL-598/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

OpenAI’s Theorem 11 already answers the question. For polynomial families on a box, the shortest list of policies covering every model from all states has exactly as many entries as the largest collection of pairwise incompatible models.

Lean proves the LP certificate test, the minimum list equality, the shared reward radius criterion and the exponential family of strict branch choices. The manuscript supplies the algorithm and its cost analysis.

The reviewers checked how the algorithm handles ties and algebraic samples. The original planning result does not imply a pivot bound for Howard’s policy iteration.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.

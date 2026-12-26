# Research record · FRL-836

[Question, revision 1](../../../../questions/FRL-836/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

For unit-variance Gaussian arms the manuscript gives a fixed-confidence bound with the exact leading coefficient, lower bounds on its additive cost and a sharp two-arm range law. At fixed budget it describes attainable recommendation tails over permutation and translation families and gives exact worst-case pointwise error prices for two benchmarks at every fixed arm count.

The finite-budget calculation keeps all thresholds on the same recommendation. A sampling rule that lets arms return matches information bounds from unequal displacements. Lean checks finite reductions, the signed observation norm, weight transfers and a deterministic error-path bound under explicit schedule and support conditions. The probability arguments, construction of general schedules from rankings and limit passages are in prose.

Formalization exposed an incorrect signed covariance identity in an earlier draft. The revised proof accounts for negative contributions and rounds that enlarge the set of labels. Two fresh independent referees passed the six scoped theorems and tested the replacement argument on exact histories and constrained projections.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.

# Research record · FRL-767

[Question, revision 1](../../../../questions/FRL-767/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

The manuscript separates logarithms of the full state count from logarithms of the compact model size. It gives an exact planning reduction, a one-log bound for candidate scopes, matching candidate-count dependence on a hidden-scope family and an arbitrary-graph minimax calculation with explicit approximation error.

Lean proves the reachability game gap, product estimates, selected-bin accounting, capped Hellinger inequality, prediction obstruction and finite minimax bounds. The manuscript supplies concentration, the circuit implementations and the computational resource analysis.

Both referees checked the oracle conventions, acyclic lower bound and unknown-scope proof. The revised proof rounds succinct reset probabilities to a common scale. The general characterization can be expensive, and the oracle may have to distinguish exponentially close values.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.

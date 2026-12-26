# Research record · FRL-839

[Question, revision 1](../../../../questions/FRL-839/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

For a fully observed linear system with both dynamics matrices unknown, full-rank Gaussian noise and a Riccati terminal cost, the manuscript derives exact leading regret constants on shrinking neighborhoods. It also gives bounds within universal factors at every shrinking radius, a policy that needs no known stabilizer, and a sharp cost for isotropic residual excitation.

Earlier work identifies the horizon rates and advocates early excitation in approximate design models. Here the cost and information of any causal controller are compared on the same trajectory. Lean checks matrix identities, the deterministic cost and design inequalities and finite query constructions. The stochastic limits, information bounds and controller analysis are in prose.

Two independent referees passed the five theorems under the stated model. They examined the residual information argument, stability on failure paths, the change of scale at a zero transition matrix, the two transition experiments and the relation to earlier rate bounds.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.

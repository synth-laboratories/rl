# Research record · FRL-760

[Question, revision 1](../../../../questions/FRL-760/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

An exact proxy on a connected analytic policy family must preserve the full ordering when both returns are nonconstant. At positive tolerance, a compact family spanning two directions can hide a real gain. Baseline safety can cause optimal regret to jump as uncertainty grows.

Lean checks the geometric criterion, analytic rigidity, compact construction, angular support and conic feasibility. The paper gives the occupancy interpretation, matching regret certificates and thresholds. The angular model compares each policy with the optimizer of the same hidden reward.

The review distinguished projected reward geometry from reference-weighted Pearson correlation. The paper specifies the projection space, treats the case of a unique proxy maximizer equal to the baseline and separates losing optimality, falling below the baseline and complete reversal.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.

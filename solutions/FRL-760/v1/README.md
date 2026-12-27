# What geometric criterion characterizes unhackable proxy rewards on infinite zero-measure policy manifolds, and what is the tight non-pessimistic Goodhart regret frontier?

FRL-760 · Submission 1 · 27 December 2026 · **Occupancy differences characterize safe proxies. A conic program computes worst-case regret under angular uncertainty.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

An exact proxy on a connected analytic policy family must preserve the full ordering when both returns are nonconstant. At positive tolerance, a compact family spanning two directions can hide a real gain. Baseline safety can cause optimal regret to jump as uncertainty grows.

Lean checks the geometric criterion, analytic rigidity, compact construction, angular support and conic feasibility. The paper gives the occupancy interpretation, matching regret certificates and thresholds. The angular model compares each policy with the optimizer of the same hidden reward.

## Question

[**What geometric criterion characterizes unhackable proxy rewards on infinite zero-measure policy manifolds, and what is the tight non-pessimistic Goodhart regret frontier?**](../../../questions/FRL-760/v1/) · Revision 1

Joar Skalse, Nikolaus H. R. Howe, Dmitrii Krasheninnikov, David Krueger. [Defining and Characterizing Reward Hacking](https://arxiv.org/pdf/2209.13085v2#page=9). Sections 5–6.1, pp. 8–9, and Figure 5, p. 8.

## Evidence

Lean 4.24.0 checked 32 declarations. The featured theorem is `FrontierRL.Secant.geometry_test`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.

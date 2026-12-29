# Can online kernel-based reinforcement learning achieve order-optimal regret across all Matérn smoothness regimes?

FRL-621 · Submission 1 · 29 December 2026 · **The proposed learner attains the information-gain rate for every positive Matérn smoothness under the catalogue’s bounded-backup assumption.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The learner freezes two value estimates and replaces them when observations show that the gap between them has closed enough. It needs no transition density.

Lean checks the finite trajectory budget and parts of the counting and spectral arguments. The regret bounds and kernel constructions use the manuscript.

## Question

[**Can online kernel-based reinforcement learning achieve order-optimal regret across all Matérn smoothness regimes?**](../../../questions/FRL-621/v1/) · Revision 1

Sattar Vakili. [Open Problem: Order Optimal Regret Bounds for Kernel-Based Reinforcement Learning](https://arxiv.org/pdf/2406.15250v1#page=3). Section 4, Open Problem, p. 3.

## Evidence

Lean 4.24.0 checked 127 declarations. The featured theorem is `StaleValues.target_budget`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.

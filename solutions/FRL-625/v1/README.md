# Can online nonstochastic control of an unknown linear system with purely adversarial disturbances achieve square-root policy regret?

FRL-625 · Submission 1 · 29 December 2026 · **The proposed uncapped rate is square root for globally Lipschitz costs. Allowing the slope to grow linearly with radius gives exponent two thirds.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

A large pulse reveals the response of an unknown system. A bounded disturbance construction limits how much a learner can learn from moving or taking large actions.

Lean checks finite testing, input costs and scalar reconstruction. The continuous experiment, system reduction and regret theorem are in the manuscript.

## Question

[**Can online nonstochastic control of an unknown linear system with purely adversarial disturbances achieve square-root policy regret?**](../../../questions/FRL-625/v1/) · Revision 1

Max Simchowitz, Karan Singh, Elad Hazan. [Improper Learning for Non-Stochastic Control](https://arxiv.org/pdf/2001.09254v1#page=10). Section 4.1, Theorem 3 vs. Theorem 5, pp. 10–11, and Section 6, p. 23.

## Evidence

Lean 4.24.0 checked 93 declarations. The featured theorem is `InputPrice.information_price`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.

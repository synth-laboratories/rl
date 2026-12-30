# What is the exact network-topology and instance-dependent scaling of the transient cost of learning in multi-queue queueing bandits?

FRL-646 · Submission 1 · 30 December 2026 · **The proposed policy bounds average total backlog on every prefix by a constant times the edge count divided by slack. No logarithmic factor is needed.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

For at least two queues and two servers the manuscript gives matching worst cases at fixed counts for small slack. It also gives a one-server law and a finite-game approximation for individual graphs.

Lean checks a single decision that works for all feasible allocations and service probabilities. The network bounds and the approximation argument require the manuscript.

## Question

[**What is the exact network-topology and instance-dependent scaling of the transient cost of learning in multi-queue queueing bandits?**](../../../questions/FRL-646/v1/) · Revision 1

Daniel Freund, Thodoris Lykouris, Wentao Weng. [The Transient Cost of Learning in Queueing Systems](https://arxiv.org/pdf/2308.07817v1#page=10). Section 3.3, Theorems 1–3, p. 10, and Section 4, Theorem 4, p. 19.

## Evidence

Lean 4.24.0 checked 83 declarations. The featured theorem is `SuccessPricing.exact_slot`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.

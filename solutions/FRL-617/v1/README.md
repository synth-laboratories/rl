# Can an oracle-efficient offline RL algorithm achieve the O(N^(−1/2)) rate under Bellman-consistent pessimism?

FRL-617 · Submission 1 · 29 December 2026 · **A polynomial number of ordinary supervised calls can leave a constant loss, even with exact Bellman closure and a covered optimal policy.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Two states can reveal separate decisions while hiding how they fit together. The lower bound allows arbitrary output policies. With a greedy selector for mixtures of critics, the proposed reduction recovers the inverse square root rate.

Lean checks finite parts of the construction, the adaptive comparison given score tails and a fresh test action, and parts of the positive bounds. The random construction, oracle laws and concentration arguments are in prose.

## Question

[**Can an oracle-efficient offline RL algorithm achieve the O(N^(−1/2)) rate under Bellman-consistent pessimism?**](../../../questions/FRL-617/v1/) · Revision 1

Ching-An Cheng, Tengyang Xie, Nan Jiang, Alekh Agarwal. [Adversarially Trained Actor Critic for Offline Reinforcement Learning](https://arxiv.org/pdf/2202.02446v2#page=6). Section 4, p. 6, and Discussion.

## Evidence

Lean 4.24.0 checked 64 declarations. The featured theorem is `Supervised.adaptive_gap`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.

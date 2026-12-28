# Why does unmodified gradient descent on self-attention over an experience-replay context prevent continual loss of plasticity while RNNs and MLPs collapse?

FRL-795 · Submission 1 · 28 December 2026 · **No. On the same replay buffer, a trained ReLU network can beat attention. Past training can also slow the head’s next adaptation.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. On a stream of one-state tasks a flattened network learns to use the latest reward, while attention without positions loses its order. On a later four-state task a trained head needs growing exposure for a fixed gain. A fresh head at the same learning rates needs bounded exposure.

Lean checks the arbitrary-depth symmetry, exact scalar variation costs, interpolation, the pathwise comparison with two-layer gradient descent and the passage constant under explicit estimates. The paper proves the stochastic bounds, proves those estimates and develops the recurrent, control and shift results.

## Question

[**Why does unmodified gradient descent on self-attention over an experience-replay context prevent continual loss of plasticity while RNNs and MLPs collapse?**](../../../questions/FRL-795/v1/) · Revision 1

Jiuqi Wang, Rohan Chandra, Shangtong Zhang. [Experience Replay Addresses Loss of Plasticity in Continual Learning](https://arxiv.org/pdf/2503.20018v1#page=2). Abstract, p. 1, Section 1, p. 2, and Sections 2–3, pp. 2–4.

## Evidence

Lean 4.24.0 checked 165 declarations. The featured theorem is `Contextual.sgd_vs_attention`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.

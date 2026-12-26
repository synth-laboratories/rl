# What is the exact rate-distortion curve D_e(B) for B-bit finite-memory control in general discounted POMDPs beyond contractive filters?

FRL-787 · Submission 1 · 26 December 2026 · **Partial characterization** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Support-preserving quantization gives a control bound beyond the stated total-variation condition. Exact curves hold for an exogenous reveal model and for a high-cost active probe. The general finite-memory curve remains open.

Lean checks the filter inequalities and finite control certificates. The paper connects these calculations to the controller models and identifies the remaining converse gaps.

## Question

[**What is the exact rate-distortion curve D_e(B) for B-bit finite-memory control in general discounted POMDPs beyond contractive filters?**](../../../questions/FRL-787/v1/) · Revision 1

Emrecan Kutay, Atilla Eryilmaz, Ness Shroff. [Finite-Memory Control of POMDPs: Fundamental Limits and Efficient Design](https://arxiv.org/pdf/2611.03414v1#page=10). Section 6, p. 10, Theorem 1, p. 4, and Theorem 2, p. 7.

## Evidence

Lean 4.24.0 checked 21 declarations. The featured theorem is `H17_01.theorem2a_four_regimes_and_sandwich`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

The initial model-generated research draft preceded this review. Its exact solver and inference provider are unconfirmed. OpenAI Codex prepared the release and checked the formalization. Separate GPT-6.2 Sol review examined the mathematical claims, the primary sources and the literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.

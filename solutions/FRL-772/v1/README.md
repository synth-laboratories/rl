# Does Value-Equivalent Sampling admit a prior-independent uniform information-ratio bound, and what minimal policy set suffices for capacity-limited Proper Value Equivalence?

FRL-772 · Submission 1 · 28 December 2026 · **No. With four actions, every optimal compressor can hide the signal an agent needs.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. At a fixed positive error budget, every best compression can make the predicted loss large compared with the information gained in play. With the model in hand, one randomized test policy per action suffices for planning in the stated accuracy range, and this number is sharp.

Lean checks the scalar information obstruction, likelihood estimates, finite trace and divergence inequalities and policy-test constructions. The paper derives the probability laws, classifies the minimizing channels, proves the regret bound in the real environment and analyzes the policy queries.

## Question

[**Does Value-Equivalent Sampling admit a prior-independent uniform information-ratio bound, and what minimal policy set suffices for capacity-limited Proper Value Equivalence?**](../../../questions/FRL-772/v1/) · Revision 1

Dilip Arumugam, Benjamin Van Roy. [Deciding What to Model: Value-Equivalent Sampling for Reinforcement Learning](https://arxiv.org/pdf/2206.02072v2#page=11). Sections 5.1–5.3, Theorems 2–5 and Corollaries 1–4, pp. 8–10, and Section 6, p. 11.

## Evidence

Lean 4.24.0 checked 118 declarations. The featured theorem is `FrontierRL.Equivalence.everyCompressor`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.

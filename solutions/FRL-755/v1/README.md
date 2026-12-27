# Are Pareto optimality, pairwise majority consistency, and ranking separability simultaneously achievable by a linear social choice rule for RLHF?

FRL-755 · Submission 1 · 27 December 2026 · **No. The three axioms conflict. A first-place majority guarantee is possible.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. On 146 alternatives, two ways to group one list of votes force different collective rankings. Requiring only that a strict majority’s first choice wins allows a polynomial-time rule that preserves unanimity and pooling.

Lean checks the finite collision and contradiction for rules on lists of linear weights, plus the main properties of the first-place rule. The paper lifts ranking rules to this model and explains the running time.

## Question

[**Are Pareto optimality, pairwise majority consistency, and ranking separability simultaneously achievable by a linear social choice rule for RLHF?**](../../../questions/FRL-755/v1/) · Revision 1

Luise Ge, Daniel Halpern, Evi Micha, Ariel D. Procaccia, Itai Shapira, Yevgeniy Vorobeychik, Junlin Wu. [Axioms for AI Alignment from Human Feedback](https://arxiv.org/pdf/2405.14758v2#page=9). Section 5, pp. 9–10, and Appendix C, Theorems C.2–C.6, pp. 18–21.

## Evidence

Lean 4.24.0 checked 59 declarations. The featured theorem is `FrontierRL.Ballot.incompatibility`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.

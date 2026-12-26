# Can random-order continual linear classification, convex POCS, and smooth interpolating last-iterate SGD achieve a logarithm-free O(1/k) rate?

FRL-809 · Submission 1 · 26 December 2026 · **Partial bounds** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

For interpolating quadratic SGD, a noncommuting tree example separates the risk from the commuting rate near the stability boundary. Half-space projections refute a pathwise proof extension. The random convex projection rate remains open.

Lean checks the quadratic estimates and projection obstructions. Zhong and Zhou separately settled the general smooth SGD logarithm question at the greedy step.

## Question

[**Can random-order continual linear classification, convex POCS, and smooth interpolating last-iterate SGD achieve a logarithm-free O(1/k) rate?**](../../../questions/FRL-809/v1/) · Revision 1

Matan Schliserman, Tomer Koren. [Near-Optimal Last-Iterate Convergence of SGD in the Smooth Interpolation Regime](https://arxiv.org/pdf/2610.25469v1#page=3). Section 1.1, Open problems, pp. 3–4, Theorem 1, p. 5, and Appendix A.1–A.2, pp. 18–20.

## Evidence

Lean 4.24.0 checked 25 declarations. The featured theorem is `H19_01.theoremA3_part2_supercommuting_risk`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

The initial model-generated research draft preceded this review. Its exact solver and inference provider are unconfirmed. OpenAI Codex prepared the release and checked the formalization. Separate GPT-6.2 Sol review examined the mathematical claims, the primary sources and the literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.

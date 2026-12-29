# Does two-step feature-primed least squares achieve O(k log d) online regret for k-sparse linear regression?

FRL-611 · Submission 1 · 29 December 2026 · **No. Even independent sign inputs defeat the two least-squares fits. Xu and coauthors already gave the adversarial obstruction.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

On one active coordinate, expected clipped loss is at least T/4 for 4T² ≤ d. The proposed raw loss law has order √d without ridge. An alternative cutoff respects the same ranking and reaches logarithmic loss for each fixed sparse target.

Lean checks the finite sign bound for each fixed coordinate, including a probability guarantee and the penalty dependence. It also checks the optimal cutoff given the target coordinate. The asymptotic curves and unknown-target guarantees are in prose.

## Question

[**Does two-step feature-primed least squares achieve O(k log d) online regret for k-sparse linear regression?**](../../../questions/FRL-611/v1/) · Revision 1

Manfred K. Warmuth, Ehsan Amid. [Open Problem: Learning Sparse Linear Concepts by Priming the Features](https://proceedings.mlr.press/v195/warmuth23a/warmuth23a.pdf#page=1). Section 1, p. 1, and Section 3, Open Problem, pp. 3–5.

## Evidence

Lean 4.24.0 checked 86 declarations. The featured theorem is `PrimeFit.sign_obstruction`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.

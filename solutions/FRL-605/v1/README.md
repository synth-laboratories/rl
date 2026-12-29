# Can online portfolio selection achieve O(d log T) regret in poly(d, log T) time per round?

FRL-605 · Submission 1 · 29 December 2026 · **Jouanne, Santoni and Scullin meet the target with exact logs and exponentials. This proposal uses arithmetic and comparisons alone.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

For arbitrary nonzero nonnegative returns, the rule attains O(d log(T+d)) regret with O(d) groups, O(d³) total real storage and O(d⁵ log²(2d)) field operations and comparisons per round.

Lean checks a conditional regret bound from the update and comparator inequalities, row histories, the merge count and parts of the conditioning and acceleration arguments. The matrix analysis and complete algorithm are proved in prose.

## Question

[**Can online portfolio selection achieve O(d log T) regret in poly(d, log T) time per round?**](../../../questions/FRL-605/v1/) · Revision 1

Tim van Erven, Dirk van der Hoeven, Wojciech Kotłowski, Wouter M. Koolen. [Open Problem: Fast and Optimal Online Portfolio Selection](https://proceedings.mlr.press/v125/van-erven20a/van-erven20a.pdf#page=1). Section 1, p. 1, and Section 3, Open Problem, pp. 3–5.

## Evidence

Lean 4.24.0 checked 44 declarations. The featured theorem is `Grouped.portfolio_bound`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.

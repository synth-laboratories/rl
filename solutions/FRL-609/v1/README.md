# Does minimax regret for weakly observable feedback graphs depend on the fractional or integer weak domination number?

FRL-609 · Submission 1 · 28 December 2026 · **The proposed cover-gap lower bound fails even at equal cover costs.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The fractional and integer cover costs can agree and grow while the cubed regret coefficient divided by that cost tends to zero. The paper gives sharp worst-case rates at each integer cover value and bounds the possible long-run coefficients. The rate for each individual graph remains open.

The finite proof constructs a policy and a family refuting the cover-gap formula. It also gives universal finite-horizon bounds, lower bounds for overlapping groups and distinct observation patterns, and the observation design identity. The extremal constructions and double-logarithmic comparison for individual graphs are derived in the paper.

## Question

[**Does minimax regret for weakly observable feedback graphs depend on the fractional or integer weak domination number?**](../../../questions/FRL-609/v1/) · Revision 1

Houshuang Chen, Zengfeng Huang, Shuai Li, Chihao Zhang. [Understanding Bandits with Graph Feedback](https://arxiv.org/pdf/2105.14260v2#page=2). Section 1, Introduction, p. 2.

## Evidence

Lean 4.24.0 checked 191 declarations. The featured theorem is `WeakCover.no_primal_lower`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.

# Can simple stochastic games with k random vertices be solved deterministically in single-exponential 2^O(k) poly(n) time?

FRL-601 · Submission 1 · 29 December 2026 · **Ibsen-Jensen and Miltersen give the deterministic fair-coin bound. OpenAI covers rational probabilities. This proposal treats a whole family of chance laws.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

A subset graph represents every attainable value order. Regular equality partitions count the shortest list of optimal strategy pairs. A sharp formula gives the common level spacing possible under probability floors.

Lean checks both directions of the spacing criterion for finite mixing rows, including the ladder obstruction and the balanced binary threshold. The game reduction, list theorem and complexity results are in prose.

## Question

[**Can simple stochastic games with k random vertices be solved deterministically in single-exponential 2^O(k) poly(n) time?**](../../../questions/FRL-601/v1/) · Revision 1

Hugo Gimbert, Florian Horn. [Solving Simple Stochastic Games with Few Random Vertices](https://arxiv.org/pdf/0712.1765v1#page=17). Conclusion, p. 17.

## Evidence

Lean 4.24.0 checked 45 declarations. The featured theorem is `OrderFloors.robust_iff`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.

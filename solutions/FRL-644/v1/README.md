# Can a model-free oracle-efficient algorithm achieve polynomial sample complexity and sharp horizon scaling in imitation learning from observation alone?

FRL-644 · Submission 1 · 30 December 2026 · **The proposed tabular method matches state paths without seeing expert actions. Arbitrary hidden action rewards make imitation impossible.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

For normalized state returns the horizon powers depend on stationarity and on how rewards can accumulate. A separate procedure for small stage rewards uses learner replay.

Lean checks the comparison of two path laws, a visit inequality and parts of the policy cuts. The sample rates require the manuscript.

## Question

[**Can a model-free oracle-efficient algorithm achieve polynomial sample complexity and sharp horizon scaling in imitation learning from observation alone?**](../../../questions/FRL-644/v1/) · Revision 1

Rahul Kidambi, Jonathan Chang, Wen Sun. [MobILE: Model-Based Imitation Learning From Observation Alone](https://arxiv.org/pdf/2102.10769v1#page=11). Section 7, Conclusions and Future Work, p. 11.

## Evidence

Lean 4.24.0 checked 46 declarations. The featured theorem is `BlindImitation.two_costs`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.

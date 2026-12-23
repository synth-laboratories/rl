# Can five feedback batches force a regret penalty with exponent 7/4?

FRL-566 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. Five imposed batches can force a penalty of order α^(7/4) relative to the sum of inverse gaps. Allowing more arms and batches gives a quadratic lower bound.

Lean checks the comparison argument, group sizes and regret bounds. The manuscript constructs the finite comparison tables from each randomized learner.

## Question

[**Can five feedback batches force a regret penalty with exponent 7/4?**](../../../questions/FRL-566/v1/) · Revision 1

Mingda Qiao, Kerui Wu. [Adversarially Batched Online Learning](https://arxiv.org/pdf/2611.17500v1#page=15). Appendix A, Discussion, p. 15, first paragraph. Section 1.1, pp. 2–3, sets the protocol. Definition 1, p. 4, defines the batch parameter. (PDF p. 15).

## Evidence

The main declaration is `FrontierRL.Batches566.five_batches`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

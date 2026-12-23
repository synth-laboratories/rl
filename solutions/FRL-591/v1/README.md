# Can weak coverage amplify corrupted comparisons by its inverse?

FRL-591 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. A fraction α of altered labels can cause policy loss of order α divided by coverage ξ. With two features and diameter one, the limiting loss has slope two in α/ξ at zero and saturates at one half.

Lean checks the ordinary-label test lower bound and the conditional decision inequality. The feature construction, statistical reductions, limiting constant and privacy extension use the written proof.

## Question

[**Can weak coverage amplify corrupted comparisons by its inverse?**](../../../questions/FRL-591/v1/) · Revision 1

Xingyu Zhou, Yulian Wu, Francesco Orabona. [A Unified Theoretical Analysis of Private and Robust Offline Alignment: from RLHF to DPO](https://arxiv.org/pdf/2505.15694v1#page=13). Appendix C, dependence on the corruption fraction, p. 13 (PDF p. 13).

## Evidence

The main declaration is `FrontierRL.LabelCoverage.inverse_coverage`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

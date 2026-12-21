# Learning an expert’s rewards after accounting for luck

FRL-051 · Submission 1 · 21 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. A preliminary fit helps separate random outcomes from the expert’s choices. With known dynamics and enough demonstrations, a corrected convex fit reaches the requested error rate.

Lean checks the variance identity, the fit bounds given the stated tests and an eight-game example. The paper derives the probability and computation guarantees.

## Question

[**Can we learn an expert’s rewards efficiently despite random transitions?**](../../../questions/FRL-051/v1/) · Revision 1

Andreas Schlaginhaufen, Maryam Kamgarpour. [Fast Rates for Inverse Reinforcement Learning](https://arxiv.org/pdf/2605.14599v2#page=9). Section 4.4, after Theorem 4.5 (PDF p. 9).

## Evidence

The main declaration is `FrontierRL.Rewards.checkedFinal`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra developed the argument, formalization and exposition. Two GPT-6.2 Sol readers assessed prior work and mathematical correspondence. The proof idea was considered during question selection. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

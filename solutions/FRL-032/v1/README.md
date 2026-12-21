# A two-state lower bound for maximum likelihood imitation

FRL-032 · Submission 1 · 21 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. Even with just two policies, maximum likelihood can pick the worse one with constant probability after H² expert demonstrations. The gap in expected return stays bounded away from zero.

This rules out the proposed rate for log-loss behavior cloning under a one-sided loss bound. A learner free to choose any policy could always hit in this game.

## Question

[**Can behavior cloning learn efficiently when every mistake is cheap?**](../../../questions/FRL-032/v1/) · Revision 1

Dylan J. Foster, Adam Block, Dipendra Misra. [Is Behavior Cloning All You Need? Understanding Horizon in Imitation Learning](https://arxiv.org/pdf/2407.15007v1#page=12). Section 3.1, footnote 14 (PDF p. 12).

## Evidence

The main declaration is `FrontierRL.Recover.checkedFailure`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra developed the argument, formalization and exposition. A separate GPT-6.2 Sol reader assessed prior work and compared the source, formal statements and manuscript. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

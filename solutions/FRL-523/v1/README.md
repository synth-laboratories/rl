# Which tied actions keep positive probability under softmax gradient flow?

FRL-523 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

**Characterization.** When at least one action pays less, only the reward maximizers with the highest initial logit survive. They split the limiting probability equally. Even a tiny lead can decide the outcome.

A short completion of the original appendix. Young and Wells describe the effect, and Zombori et al. prove the related two-level selection rule. Lean checks the allocation and rate limits for the specified flow.

## Question

[**Which tied actions keep positive probability under softmax gradient flow?**](../../../questions/FRL-523/v1/) · Revision 1

Jou Barzdukas, Jack Peck, Julian Schulz, Paulius Rauba, Steven Basart, Lennie Wells. [Demonstrating Generalization Failures via Mixtures of Conditional Policies](https://arxiv.org/pdf/2607.03478v1#page=20). Appendix A.3, Remark A.5 (PDF p. 20).

## Evidence

The main declaration is `FrontierRL.Mixture523.fullSplit`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

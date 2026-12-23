# Can robust policy comparison scale with feature dimension?

FRL-511 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. In a linear model, the learner can estimate both the center and radius of the policy comparison interval without a cost that grows with the number of states. One exploration dataset per expert environment can serve both endpoints.

The learner plans and pays for independent policy batches. Lean checks the interval argument and key inequalities. The uniform confidence proof for reusing data is written. A one-stage family gives a lower bound at fixed dimension.

## Question

[**Can robust policy comparison scale with feature dimension?**](../../../questions/FRL-511/v1/) · Revision 1

Filippo Lazzati, Alberto Maria Metelli. [Robustness in the Face of Partial Identifiability in Reward Learning](https://proceedings.iclr.cc/paper_files/paper/2026/file/af179b3066cae40d9e57241a75b9db2c-Paper-Conference.pdf#page=33). Appendix E.5, extension to continuous environments (PDF p. 33).

## Evidence

The main declaration is `FrontierRL.Robust511.recover`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

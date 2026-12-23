# Can paid-feedback bandits learn logarithmically without a rare-context penalty?

FRL-520 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. With a fixed positive query price, one rule achieves logarithmic expected regret for fixed losses with a gap and a worst-case rate of T²ᐟ³ against an oblivious adversary. The constants stay uniform as the rarest context becomes less likely.

The learner knows the finite context law. Query probabilities depend on the arm and context, with a shared regularization coefficient. Lean checks the optimization and trace inequalities. The probability argument is written.

## Question

[**Can paid-feedback bandits learn logarithmically without a rare-context penalty?**](../../../questions/FRL-520/v1/) · Revision 1

Dorian Baudry, Nathan Boyer, Patrick Rebeschini. [Linear contextual bandits with paid observations](https://arxiv.org/pdf/2510.07424v3#page=16). Section 5.3, Closing the stochastic gap (PDF p. 16).

## Evidence

The main declaration is `FrontierRL.Paid520.signed_comparisons`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

# Can bigger buffers and batches make fixed-step linear TD arbitrarily accurate?

FRL-480 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. Constant-step unprojected linear TD with a FIFO replay buffer achieves the sharper B^(-1/2) + L^(-1/2) RMS error rate, which implies the conjectured B^(-1/4) + L^(-1/4) bound.

Lean checks the full pathwise FIFO telescoping identity, mod-B block Holder bound, and main RMS rate theorem with zero prose bridge.

## Question

[**Can bigger buffers and batches make fixed-step linear TD arbitrarily accurate?**](../../../questions/FRL-480/v1/) · Revision 1

Han-Dong Lim, Donghwan Lee. [Finite-Time Analysis of Temporal Difference Learning with Experience Replay](https://arxiv.org/pdf/2306.09746v2). .

## Evidence

The main declaration is `FrontierRL.ReplayTD480.Certificate.checkedFRL480`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

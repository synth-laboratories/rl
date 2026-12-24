# Can we decide in polynomial time whether a committed negative-inspection contract meets a utility threshold?

FRL-582 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No (assuming P != NP). An explicit deterministic polynomial-time Karp reduction from Exact Cover by 3-Sets establishes strong NP-hardness with an inverse-quadratic promise gap 1/(6 m^2) over all real contracts.

Lean checks the single-signal penalty bounds, binary rounding stability, weak MLRP rational reduction validity, YES attainment, NO strict gap over all real contracts, and existential-reals quadratic formulation.

## Question

[**Can we decide in polynomial time whether a committed negative-inspection contract meets a utility threshold?**](../../../questions/FRL-582/v1/) · Revision 1

Eden Saig, Tamar Garbuz, Ariel D. Procaccia, Inbal Talgam-Cohen, Jamie Tucker-Foltz. [Adaptive Contracts for Cost-Effective AI Delegation](https://arxiv.org/pdf/2603.17212v2). .

## Evidence

The main declaration is `FrontierRL.CommittedNegativeInspection582.Certificate.checkedFullReductionTheorem`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

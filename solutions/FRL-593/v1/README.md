# Can the log K screening factor be removed against an adaptive opponent?

FRL-593 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. A reverse-KL deterioration-floor obstruction forces Delta / lambda >= (45/16) B ln(K/epsilon) - 3 B ln 2 - 4 for every valid adaptive rule and every partition (even singleton groups K_max = 1), so the log K screening factor cannot be removed.

Lean checks the calculus-free chi-square KL bound, cubic ramp telescoping identity, persistent deteriorating environment family, finite-sum adaptive KL chain rule, universal lower bound, and main disproof for any log base b > 1.

## Question

[**Can the log K screening factor be removed against an adaptive opponent?**](../../../questions/FRL-593/v1/) · Revision 1

Zhongyuan Lyu, Xiaocong Xu. [Sequential Selection against an Adaptive Opponent](https://arxiv.org/pdf/2611.30006v1). .

## Evidence

The main declaration is `FrontierRL.AdaptiveSelection593.Certificate.checkedMainDisproof`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

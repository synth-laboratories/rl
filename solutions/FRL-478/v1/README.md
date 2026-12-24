# Can randomization halve worst-case expert mistakes to within a square-root error?

FRL-478 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. An Advice-Alternation Learner gives M_D(n, k) <= 2k + 2^(n-1) - 1 while a finite-uniform involution lower bound gives M(n, k) >= k + Omega(sqrt(k ln n)), refuting M(n, k) <= (1/2) M_D(n, k) + C sqrt(M_D(n, k)) for every finite constant C.

Lean checks the complement-paired Advice-Alternation upper bound, the finite-uniform stopping-time involution, the exact binomial partial-sum recurrence, elementary tail bounds, and the main disproof.

## Question

[**Can randomization halve worst-case expert mistakes to within a square-root error?**](../../../questions/FRL-478/v1/) · Revision 1

Yuval Filmus, Steve Hanneke, Idan Mehalel, Shay Moran. [Optimal Prediction Using Expert Advice and Randomized Littlestone Dimension](https://arxiv.org/pdf/2302.13849v4). .

## Evidence

The main declaration is `FrontierRL.ExpertHalving478.Certificate.checkedMainDisproof`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

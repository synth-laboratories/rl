# Can adaptive preference queries make the confidence cost depend on shortlist size?

FRL-592 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. A single sequential randomized preference-comparison algorithm achieves expected sample complexity O(sum_i g_i^(-2) [log(k/delta) + log log(e^e / g_i)]) with confidence cost depending on shortlist size k rather than total pool size n.

Lean checks the base-algorithm guarantee, elimination-round guarantee, iterated-log convexity, PAC extreme and top-k reductions, and main shortlist-cost theorem.

## Question

[**Can adaptive preference queries make the confidence cost depend on shortlist size?**](../../../questions/FRL-592/v1/) · Revision 1

Wenbo Ren, Jia Liu, Ness B. Shroff. [The Sample Complexity of Best-k Items Selection from Pairwise Comparisons](https://proceedings.mlr.press/v119/ren20a/ren20a.pdf). .

## Evidence

The main declaration is `FrontierRL.ShortlistCost592.Certificate.checkedMainShortlistCostTheorem`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

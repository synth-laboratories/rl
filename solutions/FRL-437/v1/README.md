# How quickly does cross-entropy TD approach zero successor probabilities?

FRL-437 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Cross-entropy TD successor learning exhibits four sharp rate regimes: 0, Theta(k^(-b)), Theta(k^(-2(1-b))), and Theta(k^(-min(b, 2(1-b)))) with crossover at b = 2/3, and zero successor entries always decay at Theta(k^(-2(1-b))).

Lean checks all four exact upper and lower rate regimes and the universal Theta(k^(-2(1-b))) rate for zero successor probabilities.

## Question

[**How quickly does cross-entropy TD approach zero successor probabilities?**](../../../questions/FRL-437/v1/) · Revision 1

Shantanu Thakoor, Mark Rowland, Diana Borsa, Will Dabney, Rémi Munos, André Barreto. [Generalised Policy Improvement with Geometric Policy Composition](https://arxiv.org/pdf/2206.08736v1). .

## Evidence

The main declaration is `FrontierRL.SuccessorCE437.Certificate.checkedSharpFourRegimeRates`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

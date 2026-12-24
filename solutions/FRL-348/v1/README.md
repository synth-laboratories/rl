# Can one fixed-budget learner attain the best error exponent on every thresholding instance?

FRL-348 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. For every K >= 2, the consistent pointwise supremum error exponent on unit-variance Gaussian thresholding bandits is (1/2) min_i mu_i^2, whereas every consistent fixed-budget learner suffers a hypercube minimax ceiling of at most 2K / (K + 1)^2 < 1/2.

Lean checks the exact K-stream coupling, consistent upper bound, sequential certification family attaining (1/2) min_i mu_i^2, hypercube Bayes lower bound, minimax ceiling 2K / (K + 1)^2, and main disproof.

## Question

[**Can one fixed-budget learner attain the best error exponent on every thresholding instance?**](../../../questions/FRL-348/v1/) · Revision 1

Rémy Degenne. [On the Existence of a Complexity in Fixed Budget Bandit Identification](https://proceedings.mlr.press/v195/degenne23a/degenne23a.pdf). .

## Evidence

The main declaration is `FrontierRL.Thresholding348.Certificate.checkedMainDisproof`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

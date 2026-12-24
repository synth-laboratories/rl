# Which finite return statistics have exact Bellman recursions?

FRL-177 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Unrestricted Bellman closure is equivalent to a semigroup quotient with unique affine-compatible representation; under weak or Wasserstein-p continuity every finite Bellman-closed statistic is a continuous function of finite exponential-polynomial moments, yielding a five-family scalar dichotomy.

Lean checks the algebraic equivalence, axiom-free Borsuk-Ulam for all m >= 1, mixture cancellativity, translation-invariant ODE classification, weak and Wasserstein-p continuity theorems, five-family scalar dichotomy, and vector fiber-dimension drop.

## Question

[**Which finite return statistics have exact Bellman recursions?**](../../../questions/FRL-177/v1/) · Revision 1

Alexandre Marthe. [Risk-Sensitive Planning in Markov Decision Processes: Distributional Perspective and Entropic Front](https://amarthe.github.io/files/manuscrit.pdf). .

## Evidence

The main declaration is `FrontierRL.BellmanClosed177.Certificate.checkedTheorem2ContinuousCharacterization`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

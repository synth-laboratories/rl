# Can intelligent data ordering accelerate SGD without a dimension penalty?

FRL-493 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. An explicit C-infinity mu-strongly convex L-smooth simplex-coupled family forces final suboptimality at least c_abs min(d - 3, n) L nu^2 / (mu^2 n^2 K^2) for every constant step size and every ordering sequence, ruling out dimension-free acceleration.

Lean checks the balanced simplex block lower bound, global mu-strong convexity and L-smoothness, step-size trapping, excursion and geometric tail tiling, Theorem 1, Corollary 2, and direct existential negation.

## Question

[**Can intelligent data ordering accelerate SGD without a dimension penalty?**](../../../questions/FRL-493/v1/) · Revision 1

Jaeyoung Cha, Jaewook Lee, Chulhee Yun. [Tighter Lower Bounds for Shuffling SGD: Random Permutations and Beyond](https://proceedings.mlr.press/v202/cha23a/cha23a.pdf). .

## Evidence

The main declaration is `FrontierRL.SGDOrdering493.Certificate.checkedNoDimensionFreeRule`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

# What is the sharp cost ratio for finding one verified answer?

FRL-564 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The sharp universal cost ratio for finding one verified answer is exactly C* = 2, with exact price-dependent ratio C*(g, v) = 1 + v / (g + v) for every g, v > 0.

Lean checks the submartingale informed benchmark, randomized and deterministic Best-of-M upper bounds, Reciprocal Abel-Laplace lemma, null-environment lower bound, and exact values C*(g, v) and C* = 2.

## Question

[**What is the sharp cost ratio for finding one verified answer?**](../../../questions/FRL-564/v1/) · Revision 1

Shaddin Dughmi, Mahdi Haghifam, Yusuf Hakan Kalayci. [Adaptive Generate-Rank-Verify: Inference-Time Search with Costly Verification](https://arxiv.org/pdf/2605.17609v3). .

## Evidence

The main declaration is `FrontierRL.VerifySearch564.Certificate.checkedExactUniversalRatio`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

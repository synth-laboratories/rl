# How many comparisons are needed to rank items with several noisy judges?

FRL-518 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

**Matching bounds.** The cost at a fixed instance is governed, up to logarithms, by the best way to distinguish each pair of neighbors. Even a near tie can be cheap if the two items perform very differently against a third.

Every procedure must work on every instance. The fastest procedure may differ from one instance to the next. Lean checks the counting argument and finite cost bounds. The manuscript supplies the stopping and tree arguments.

## Question

[**How many comparisons are needed to rank items with several noisy judges?**](../../../questions/FRL-518/v1/) · Revision 1

Tao Jin, Yue Wu, Quanquan Gu, Farzad Farnoud. [Ranking with Multiple Oracles: From Weak to Strong Stochastic Transitivity](https://raw.githubusercontent.com/mlresearch/v267/main/assets/jin25h/jin25h.pdf#page=8). Section 7, question after the discussion of strong stochastic transitivity (PDF p. 8).

## Evidence

The main declaration is `FrontierRL.Judges518.lower`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

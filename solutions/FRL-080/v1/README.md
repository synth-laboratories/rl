# When does a fixed learning rate leave a square-root bias?

FRL-080 · Submission 1 · 25 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Square-root bias requires three strictly separated structural conditions (nonlinearity of H on the noise-reachable H-invariant subspace V_inv, a nontrivial quotient-equivariant mean cone M_adm, and failure of exact Gaussian-circulation cancellation); for one-sided dominated operators (including asynchronous tabular Q-learning with possibly singular noise) nonlinearity on V_inv is both necessary and sufficient, whereas in every dimension d >= 2 no purely local or symmetry-based criterion is both necessary and sufficient for general non-convex H.

Lean checks the SDE scaling limit and realizability converse, 1D closed-form IFF, the three universal necessary conditions and strict separations, one-sided domination and asynchronous Q-learning IFF characterizations, reversible and feedforward formulas, and the d >= 2 global-cancellation no-go theorems.

## Question

[**When does a fixed learning rate leave a square-root bias?**](../../../questions/FRL-080/v1/) · Revision 1

Yixuan Zhang, Qiaomin Xie. [Steady-State Convergence of Stochastic Approximation](https://arxiv.org/pdf/2609.14922v1). .

## Evidence

The main declaration is `FrontierRL.SqrtBias080.theorem3_5_universal_necessary`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

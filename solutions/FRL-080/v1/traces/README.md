# Research record · FRL-080

[Question, revision 1](../../../../questions/FRL-080/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Square-root bias requires three strictly separated structural conditions (nonlinearity of H on the noise-reachable H-invariant subspace V_inv, a nontrivial quotient-equivariant mean cone M_adm, and failure of exact Gaussian-circulation cancellation); for one-sided dominated operators (including asynchronous tabular Q-learning with possibly singular noise) nonlinearity on V_inv is both necessary and sufficient, whereas in every dimension d >= 2 no purely local or symmetry-based criterion is both necessary and sufficient for general non-convex H.

Lean checks the SDE scaling limit and realizability converse, 1D closed-form IFF, the three universal necessary conditions and strict separations, one-sided domination and asynchronous Q-learning IFF characterizations, reversible and feedforward formulas, and the d >= 2 global-cancellation no-go theorems.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

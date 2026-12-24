# Research record · FRL-454

[Question, revision 1](../../../../questions/FRL-454/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

No. On an explicit minimal 3-state, 2-dimensional rational upper-triangular transition matrix satisfying Assumption 1, a non-leading subspace attracts a positive-measure open set of initializations.

Lean checks the rational 3-state transition matrix, sum-of-squares Assumption 1 certificate, integer Lyapunov matrix, Picard-Lindelof flow, and 6D positive-measure basin of attraction.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

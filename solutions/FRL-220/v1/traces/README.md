# Research record · FRL-220

[Question, revision 2](../../../../questions/FRL-220/v2) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

No. An explicit smooth rational one-dimensional witness q(x) = x^2 / (4(1+x^2)) escapes into (5/16, 1/2] with |Phi'(x_K)| > 1/5 for every choice of step sizes, batch sizes, and horizon.

Lean checks the smooth rational witness, deterministic escape invariant, and uniform gradient lower bound across all parameters.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

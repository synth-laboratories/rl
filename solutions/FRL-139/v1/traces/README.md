# Research record · FRL-139

[Question, revision 1](../../../../questions/FRL-139/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

No. Exact episode-total feedback cannot match the step-labeled O_tilde(H sqrt(C log(|M|/delta) / n)) rate uniformly: the exact minimax rate is Theta_tilde(min(H, H sqrt(C log(|M|/delta)/n) + H^(3/2) C log(|M|/delta)/n)) with sharp uniform exponent alpha* = 5/4.

Lean checks the two-highway parity-switching bridge disproof, m-copy minimax lower bound, dyadic square-function and discrete Fourier transfers, variance-aware MLE upper bound, and sharp horizon-gap characterization.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

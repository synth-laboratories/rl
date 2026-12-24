# Research record · FRL-585

[Question, revision 1](../../../../questions/FRL-585/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. RAW-UCB is nearly minimax across all shared-depletion-clock partitions with universal constants C = 1350 and logarithmic exponent b = 2/3 (and b = 1), matching the optimal rate uniformly.

Lean checks the water-filling concentration, RAW-UCB upper bound, Gaussian Pinsker stationary lower bound, dyadic nonstationary lower bound, and main near-minimax theorem.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

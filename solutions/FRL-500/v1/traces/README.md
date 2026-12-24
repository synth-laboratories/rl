# Research record · FRL-500

[Question, revision 1](../../../../questions/FRL-500/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Offline forward-KL learning achieves the sharp three-regime minimax rate M = min(1, sqrt(CSA/n), eta SAC^2/n) up to logarithmic factors, leaving the fast-rate regime at the exact crossover n ~ eta^2 C^3 SA.

Lean checks the three-regime upper bound, matching minimax lower bound, and exact fast-to-slow crossover scaling.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

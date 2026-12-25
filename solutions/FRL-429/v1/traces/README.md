# Research record · FRL-429

[Question, revision 1](../../../../questions/FRL-429/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. For every K >= 2, an explicit anytime Best-of-Both-Worlds policy (Hybrid Ada-Tsallis + Monotone Epoch-Adaptive Log-Barrier FTRL) achieves adversarial regret <= 50 sqrt(K T) against all adaptive adversaries, O_{K,Delta}(log T) stochastic regret on every [0, 1]^K law, and exact small-gap Bernoulli leading constant <= 1/2.

Lean checks the Hybrid Ada-Tsallis and epoch-adaptive log-barrier FTRL policy, adversarial O(sqrt(K T)) regret against adaptive adversaries, logarithmic stochastic regret, the exact 1/2 small-gap Bernoulli constant, and the combined Best-of-Both-Worlds main theorem.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

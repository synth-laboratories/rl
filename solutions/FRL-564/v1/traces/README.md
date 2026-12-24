# Research record · FRL-564

[Question, revision 1](../../../../questions/FRL-564/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

The sharp universal cost ratio for finding one verified answer is exactly C* = 2, with exact price-dependent ratio C*(g, v) = 1 + v / (g + v) for every g, v > 0.

Lean checks the submartingale informed benchmark, randomized and deterministic Best-of-M upper bounds, Reciprocal Abel-Laplace lemma, null-environment lower bound, and exact values C*(g, v) and C* = 2.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

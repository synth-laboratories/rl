# Research record · FRL-330

[Question, revision 1](../../../../questions/FRL-330/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. For every d >= 2 and d <= K <= 2^d, there exists a fixed full-rank K-arm set X in R^d such that liminf_{T -> infinity} R(d, K, T) / sqrt(T) >= (1/400) sqrt(d max(1, log(K/d))), matching Ito's upper bound.

Lean checks the Yao reduction, base simplex bound, deterministic quadratic polynomial code over F_p, stopped-prefix reverse-KL inequality, self-contained Bertrand's postulate, and main minimax lower bound.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

# Research record · FRL-560

[Question, revision 1](../../../../questions/FRL-560/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

The sharp minimax l_p confidence cost satisfies (1/1500) Psi_{p,delta} <= Q_{p,delta} <= 5600 Psi_{p,delta} uniformly over all K, J >= 1, p in [1, infinity], and delta in (0, 1/4] in the explicit large-budget regime.

Lean checks the Lugosi-Mendelson and clipped median-of-means upper bounds, adaptive martingale and rearrangement lower bounds, and full two-sided sharp minimax theorem.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

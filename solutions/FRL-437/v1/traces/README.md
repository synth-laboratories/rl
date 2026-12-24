# Research record · FRL-437

[Question, revision 1](../../../../questions/FRL-437/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Cross-entropy TD successor learning exhibits four sharp rate regimes: 0, Theta(k^(-b)), Theta(k^(-2(1-b))), and Theta(k^(-min(b, 2(1-b)))) with crossover at b = 2/3, and zero successor entries always decay at Theta(k^(-2(1-b))).

Lean checks all four exact upper and lower rate regimes and the universal Theta(k^(-2(1-b))) rate for zero successor probabilities.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

# Research record · FRL-578

[Question, revision 1](../../../../questions/FRL-578/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Both two-draw leave-one-out REINFORCE and two-draw group-mean centering obey the exact regret power law E[R_T] = Theta(T^(1 - Lambda / (K eta))) on every K-armed bandit (K >= 3) with strictly decreasing means and finite starvation constant Lambda.

Lean checks the warm-start and tube-survival bounds, ultrametric coupling, infinite-horizon ruin bound, regret-to-ruin reduction, and matching upper and lower regret exponents.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

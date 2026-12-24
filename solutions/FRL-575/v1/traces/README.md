# Research record · FRL-575

[Question, revision 1](../../../../questions/FRL-575/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

The sharp minimax cumulative regret order in T is Theta_tilde(sqrt(T)), proving that the T^(2/3) upper rate is not tight: DOUBLING-GAUGE-UCB achieves O(sqrt(T log(2T))) uniformly while every adaptive policy incurs at least (1/60) sqrt(T).

Lean checks benchmark attainment, concave sandwich and radial gauge, max-volume simplex rounding, recursive minimization and certified Opt, 2K-tape concentration, uniform sqrt(T log(2T)) upper bound, (1/60) sqrt(T) lower bound, and T^(2/3) refutation.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

# Research record · FRL-132

[Question, revision 1](../../../../questions/FRL-132/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. Whenever finite-stage game values converge uniformly to v on S, players can choose epsilon-optimal strategies whose expected cumulative payoff tracks t v(s) uniformly within (33/32) epsilon < 3 epsilon across all t in [0, 1].

Lean checks minimax value equivalence, strict hyperplane separation and Caratheodory, 1-Lipschitz Shapley-operator and observable-state block-concatenation bounds, Theorem 1 and Corollary 1 under both frameworks, and behavioral realization under perfect recall.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

# Research record · FRL-555

[Question, revision 1](../../../../questions/FRL-555/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. A single deterministic preference-free exploration-and-planning algorithm (PF-UCB-B) serves all convex reward weights simultaneously using O_tilde((min(d, S) H^2 S A / epsilon^2) + (H^2 S^2 A / epsilon)) episodes with quadratic horizon dependence.

Lean checks the MDP model and law of total variance, domination and variance bounds, concentration and epsilon-net grids, log-inversion sample bound, and main preference-free MORL theorem.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

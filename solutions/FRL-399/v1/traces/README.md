# Research record · FRL-399

[Question, revision 1](../../../../questions/FRL-399/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. For every k >= 0, there exists an explicit communicating and even strictly ergodic (k+2)-state, 2-action average-reward MDP with rewards in [0, 1] and bias span D in (0, 1] on which every span-constrained iterate sequence (V^0, ..., V^k) and every greedy policy pi_k suffers policy loss Omega(1/(k+1)), with worst-case supremum at least 2/(k+1) for k >= 1 and 1 for k = 0.

Lean checks Bellman optimality, deterministic and strictly ergodic chain structures, span-constrained Krylov subspace invariance and greedy policy selection, single-instance lower bounds, and the communicating and ergodic supremum theorems.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

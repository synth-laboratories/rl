# Research record · FRL-440

[Question, revision 1](../../../../questions/FRL-440/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. Exact naive Q(lambda) control converges geometrically to Q* on every finite discounted MDP for all lambda in [0, 1] whenever the persistent off-policy L1 mismatch satisfies lambda gamma epsilon < 2(1 - gamma)^2 (1 - lambda gamma).

Lean checks the finite-extremum resolvent identities, asymmetric Lyapunov contraction, and geometric convergence for both deterministic and stochastic greedy tie choices.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

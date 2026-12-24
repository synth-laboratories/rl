# Research record · FRL-387

[Question, revision 1](../../../../questions/FRL-387/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

No burn-in-free all-K bound holds (single-episode regret is Omega(R_* (S + A)) for signed rewards), whereas SM-OVO achieves minimax leading-term regret 130 R_* sqrt(S A K) Lambda_max + 102000 R_* S^2 A Lambda_max^2 depending on non-optimal horizon T_max only logarithmically.

Lean checks the structural characterization, single-state and alternating-lock burn-in lower bounds, all-K disproof, concentration and feasibility, sign-free variance telescoping, and SM-OVO regret bound.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

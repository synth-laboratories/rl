# Research record · FRL-582

[Question, revision 1](../../../../questions/FRL-582/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

No (assuming P != NP). An explicit deterministic polynomial-time Karp reduction from Exact Cover by 3-Sets establishes strong NP-hardness with an inverse-quadratic promise gap 1/(6 m^2) over all real contracts.

Lean checks the single-signal penalty bounds, binary rounding stability, weak MLRP rational reduction validity, YES attainment, NO strict gap over all real contracts, and existential-reals quadratic formulation.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

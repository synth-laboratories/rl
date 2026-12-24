# Research record · FRL-593

[Question, revision 1](../../../../questions/FRL-593/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

No. A reverse-KL deterioration-floor obstruction forces Delta / lambda >= (45/16) B ln(K/epsilon) - 3 B ln 2 - 4 for every valid adaptive rule and every partition (even singleton groups K_max = 1), so the log K screening factor cannot be removed.

Lean checks the calculus-free chi-square KL bound, cubic ramp telescoping identity, persistent deteriorating environment family, finite-sum adaptive KL chain rule, universal lower bound, and main disproof for any log base b > 1.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

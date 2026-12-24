# Research record · FRL-478

[Question, revision 1](../../../../questions/FRL-478/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

No. An Advice-Alternation Learner gives M_D(n, k) <= 2k + 2^(n-1) - 1 while a finite-uniform involution lower bound gives M(n, k) >= k + Omega(sqrt(k ln n)), refuting M(n, k) <= (1/2) M_D(n, k) + C sqrt(M_D(n, k)) for every finite constant C.

Lean checks the complement-paired Advice-Alternation upper bound, the finite-uniform stopping-time involution, the exact binomial partial-sum recurrence, elementary tail bounds, and the main disproof.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

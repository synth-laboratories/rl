# Research record · FRL-495

[Question, revision 1](../../../../questions/FRL-495/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

The sharp minimax sample complexity of single-state expert imitation satisfies (1/427) Psi <= R(N, H, B, mu) <= 4 Psi with Psi = min(H, HB/N, mu H ln B / (N ln(mu + 1))) and zero polylogarithmic gap.

Lean checks both the upper-bound algorithm and the matching minimax lower bound with explicit constants 1/427 and 4.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

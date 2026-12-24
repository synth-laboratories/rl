# Research record · FRL-160

[Question, revision 1](../../../../questions/FRL-160/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. Unified Monotone Bernstein Q-Learning with dyadic bucketing and two-fold subsampling VI-LCB achieves reward-agnostic exploration in at most 1.5e12 (S A H^3 / epsilon^2) ln^2(eH) ln^2(SAHM / (epsilon delta)) total episodes with zero burn-in cost.

Lean checks monotone Bernstein Q-learning, inverse-count coverage and dyadic hitting bounds, Stack-of-Tapes decoupling, monotone VI-LCB pessimism, exact scale cancellation, and the uniform zero-burn-in theorem.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

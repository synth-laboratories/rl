# Research record · FRL-428

[Question, revision 1](../../../../questions/FRL-428/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. An explicit deterministic measurable hybrid clock-and-count true-index policy for Gaussian bandits simultaneously attains minimax regret <= 3120 sqrt(K T), sub-UCB instance-dependent regret <= 1.1e9 sum_{Delta_i > 0} (Delta_i + log(T) / Delta_i), and exact Lai-Robbins asymptotic optimality lim_{T -> infinity} R_T(mu) / log T = sum_{Delta_i > 0} 2 / Delta_i.

Lean checks the hybrid clock-and-count true-index policy measurability and construction, the minimax sqrt(K T) upper bound, the sub-UCB instance-dependent bound, exact Lai-Robbins asymptotic optimality, and simultaneous tri-optimality.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

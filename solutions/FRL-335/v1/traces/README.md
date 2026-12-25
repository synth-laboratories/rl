# Research record · FRL-335

[Question, revision 1](../../../../questions/FRL-335/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. For every fixed number of arms d >= 2, real mean vector mu, and independent proper Gaussian priors N(mu_{i,0}, v_{i,0}) with v_{i,0} > 0, the exact undiscounted finite-horizon Gittins index strategy attains the exact Lai-Robbins logarithmic regret lim_{n -> infinity} R_mu(n) / log n = sum_{i : Delta_i > 0} 2 / Delta_i.

Lean checks shift invariance of the finite-horizon Gittins index, the sharp prophet upper bound and two-stage lower bound on alpha(v, h), both upper and lower asymptotic regret bounds, and exact Lai-Robbins asymptotic optimality.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

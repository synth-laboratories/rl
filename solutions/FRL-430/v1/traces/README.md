# Research record · FRL-430

[Question, revision 1](../../../../questions/FRL-430/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. For every known kurtosis bound kappa_0 > 1 and K >= 2 arms, the explicit Borel-measurable anytime policy Kurtosis-KL_inf-UCB is consistent on H_{kappa_0}^K and attains the exact Burnetas-Katehakis logarithmic regret limsup_{n -> infinity} R_n / log n <= sum_{i : Delta_i > 0} Delta_i / D_{kappa_0}(nu_i, mu*).

Lean checks convex location-scale slicing and 3D strong duality, the universal ceiling D_infinity(kappa_0) and dispersion continuity, Ville supermartingale anytime upper-tail and three-regime exponential lower-tail concentration, policy measurability, and exact Burnetas-Katehakis asymptotic optimality.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

# Research record · FRL-450

[Question, revision 1](../../../../questions/FRL-450/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. Exact finite-horizon Bayes-optimal three-arm Gaussian best-arm identification achieves exponential simple-regret decay liminf -(1/T) log R_mu(T) >= Delta_min^4 / (393216 Delta_max^2) > 0 at every pairwise-distinct mean vector, hence for Lebesgue-almost every mu in R^3.

Lean checks the flat-prior Gaussian Bellman recursion, the deterministic count-cap theorem N_i(T) < (2/3)T, the exact two-arm reduction and margin bound, and the Lebesgue-almost-everywhere exponential decay theorem.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

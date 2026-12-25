# Research record · FRL-813

[Question, revision 1](../../../../questions/FRL-813/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. Whenever RL/epsilon >= 3/2 in any dimension d >= 2, weakly optimal continual learning of linear regression slabs on a b-bit fixed-point grid forces linear-in-T memory growth Omega_d(T b) up to T <= c_d 2^((d-1)/(d+1) b) and saturates at the exact exponential lattice-polytope ceiling Theta_d(2^(d(d-1)/(d+1) b)), strictly refuting O(poly(d, b))-bit summaries (with an explicit integer paraboloid lower bound at least c_d 2^((d-1)/2 b) bits, a sharp 0-bit boundary at RL/epsilon <= 1, and finite-state impossibility on continuous [-R, R]^d even at T = 1).

Lean checks the Knoblauch-Diethe state-separation theorem, half-space slab realization for RL/epsilon >= 3/2, 0-bit optimality at RL/epsilon <= 1 and y = 0, the non-nested inseparable counterexample, universal exposed-edge separation, the explicit integer paraboloid exponential lower bound across all d >= 2, continuous transfer, and T = 1 finite-state impossibility; Farey-Jarnik d = 2 and general-d tilted paraboloid saturation exponents and matching upper bounds are proved in the manuscript.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

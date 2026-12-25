# Research record · FRL-812

[Question, revision 1](../../../../questions/FRL-812/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

At T = 2 under isotropic task weights, sample replay of any rank is benign if and only if rank-1 replay is benign, equivalently k <= 1 or active principal-angle spread theta_max - theta_min <= pi/4, with globally optimal top-m spectral coreset maximizing lambda_i(1 - lambda_i); for T >= 3, universal rank-1 reduction holds, no pairwise principal-angle threshold prevents harmful replay whenever d >= T + 1 (sharp), and a causal online spectral coreset guarantees Loewner dominance Sigma_tilde_t <= Sigma_t at every step.

Lean checks the T = 2 master replay and rank-1 variance identities, the exact 4-way T = 2 IFF and explicit harmful witness, global optimality and pointwise benignness of the top-m spectral coreset, the multi-task master identity and universal rank-1 reduction, and the commuting and eigenvector Loewner dominance and trace-monotonicity engine; Halmos CS reduction, pointwise, F_max, and random-replay laws, the d >= T + 1 impossibility, and multi-step online induction are proved in the manuscript.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

# Research record · FRL-348

[Question, revision 1](../../../../questions/FRL-348/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

No. For every K >= 2, the consistent pointwise supremum error exponent on unit-variance Gaussian thresholding bandits is (1/2) min_i mu_i^2, whereas every consistent fixed-budget learner suffers a hypercube minimax ceiling of at most 2K / (K + 1)^2 < 1/2.

Lean checks the exact K-stream coupling, consistent upper bound, sequential certification family attaining (1/2) min_i mu_i^2, hypercube Bayes lower bound, minimax ceiling 2K / (K + 1)^2, and main disproof.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

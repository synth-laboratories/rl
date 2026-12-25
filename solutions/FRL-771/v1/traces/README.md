# Research record · FRL-771

[Question, revision 1](../../../../questions/FRL-771/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Two minimax-debiased one-step latent objectives (MLE-DF and DVL-Bellman) break both self-predictive collapse and open-loop compounding simultaneously to achieve polynomial offline sample complexity under state-action coverage C_sa(pi) with zero observation decoder, paired with verifiable model-side coverage C_M(pi) and Lipschitz value smoothness L_M (while a sharp counterexample refutes rescuing open-loop reward prediction via C_M and 1-Lipschitz V_M alone).

Lean checks the 34 structural, information-theoretic, population-debiasing, latent-simulation, Hellinger-variance, coverage change-of-measure, dual-coverage, Kantorovich-Rubinstein, and parametric counterexample theorems; i.i.d. finite-sample concentration and variance-telescoping sharpening are proved in the manuscript.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

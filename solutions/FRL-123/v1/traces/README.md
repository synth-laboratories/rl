# Research record · FRL-123

[Question, revision 1](../../../../questions/FRL-123/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

No. On an explicit 3-state finite MDP with 21 actions at s, uniformly bounded transition-dependent rewards, gamma = 99/100 >= 1/2, fixed full-support reset law mu_0, and exploration exponent theta = 3/5, Delattre-Fournier Algorithm 2 initialized at Q_0 = 0 fails to converge to V* with positive probability (sustaining a persistent suboptimality gap >= 9005/199).

Lean checks the 3-state asynchronous burst-crash MDP, optimal values and strict gap, initialization event positive probability, inductive lock-in on the good trajectory event, burst-crash martingale tail bounds, and the main positive-probability non-convergence disproof.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

# Research record · FRL-410

[Question, revision 1](../../../../questions/FRL-410/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

The tight joint asymptotic mistake bound with fallible experts and correctness-only feedback is M(n, k, r) = Theta(k log_k n + r) across all integers n >= k >= 2 and r >= 0, with explicit bounds (1/8) k log_k n + (1/2) r <= M(n, k, r) <= 19 k log_k n + 32 r and a budget-agnostic stage-doubling learner achieving the same optimal order.

Lean checks binary entropy and discrete information theory, single-round multiclass mismatch tradeoff, finite-horizon Bayes and Von Neumann minimax duality, unbounded-horizon upper bound, matching lower bound, sharp characterization, and budget-agnostic doubling.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

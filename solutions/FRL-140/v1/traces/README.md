# Research record · FRL-140

[Question, revision 1](../../../../questions/FRL-140/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. Proper non-adaptive end-to-end ERM using only terminal-state queries achieves n_s = n_q <= O((1/epsilon) (d log(d T |S| / epsilon) + log(1/delta))), uniformly bounded by one degree-3 polynomial in d, log(2|S|), 1/epsilon, log(1/delta), and log(2T).

Lean checks the effective-alphabet restriction, self-contained Natarajan lemma, realizable ERM symmetrization, self-contained measurable projection theorem, threshold-parity Omega(log T) sharpness, and main theorem.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

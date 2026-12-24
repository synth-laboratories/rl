# Research record · FRL-468

[Question, revision 1](../../../../questions/FRL-468/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. On a two-mean family with T = K^3 and n_0 = K^2, KL-UCB-Switch traps the optimal arm with probability above 1/8 when MOSS collapses, forcing a regret ratio of order K / log K -> infinity.

Lean checks the full measure-theoretic kInf construction, arm-trapping probability bound, and unbounded regret-ratio theorem.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

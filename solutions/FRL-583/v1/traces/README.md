# Research record · FRL-583

[Question, revision 1](../../../../questions/FRL-583/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

No (assuming P != NP). Joint optimization of a peer audit and its scoring rule is NP-hard with an inverse-polynomial gap Delta > 1/(9600 n^3), via an explicit exchangeable latent-mixture reduction from CLIQUE.

Lean checks the model and world lemmas, reduction instance and bounds, exact-PSD {0,1}-diagonal YES completeness, PSD-free NO soundness, and Lipschitz/dyadic CLIQUE reduction.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

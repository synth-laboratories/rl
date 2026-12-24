# Research record · FRL-344

[Question, revision 1](../../../../questions/FRL-344/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. There exists a unique symmetric Borel probability distribution D on R whose independent perturbations reproduce two-arm half-Tsallis FTRL exactly; D is infinitely divisible with a smooth even positive density and finite first moment.

Lean checks the FTRL-FTPL quantile equivalence, normal-variance-mixture construction, branch-cut rotation, all five integer Bernstein positivity certificates in the kernel, Complete Bernstein representation, and existence-uniqueness theorem.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

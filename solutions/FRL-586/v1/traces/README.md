# Research record · FRL-586

[Question, revision 1](../../../../questions/FRL-586/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. An explicit bounded peer-prediction mechanism with k = 5 alternating super-exponential epochs drives Hedge raters on three signals to settle almost surely on a common relabeling.

Lean checks pathwise bijection dominance, Hedge and epoch factorization, Hoeffding and lattice anti-concentration, super-exponential growth and inductive lock-in, Ionescu-Tulcea almost-sure convergence, and the main theorem.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

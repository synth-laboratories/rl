# Research record · FRL-592

[Question, revision 1](../../../../questions/FRL-592/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Yes. A single sequential randomized preference-comparison algorithm achieves expected sample complexity O(sum_i g_i^(-2) [log(k/delta) + log log(e^e / g_i)]) with confidence cost depending on shortlist size k rather than total pool size n.

Lean checks the base-algorithm guarantee, elimination-round guarantee, iterated-log convexity, PAC extreme and top-k reductions, and main shortlist-cost theorem.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

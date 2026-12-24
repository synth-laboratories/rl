# Research record · FRL-506

[Question, revision 1](../../../../questions/FRL-506/v1) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

No. Deciding the exact universal worst-case threshold V_uni >= lambda across finite rational multiple-environment MDPs is undecidable (Pi_1^0-complete) already at |E| = 16 environments and |A| = 2 actions for both reachability and parity objectives.

Lean checks the valid reduction and parity equivalence, check-tree invariance and compensation, rank-one drift, halting soundness, non-halting completeness, and exact threshold variants.

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, Lean 4.24.0 formalization, adversarial referee review, and exposition. An independent Gemini 4 Neon XHigh audit session replayed the Lean declarations from a clean invocation against the same pinned compiler and mathlib, checked correspondence with the frozen question specification, and ran a web literature review. A human still needs to review the mathematical argument and its correspondence to the source question. No priority claim is made.

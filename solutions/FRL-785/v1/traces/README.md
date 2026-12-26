# Research record · FRL-785

[Question, revision 1](../../../../questions/FRL-785/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

On a center-biased path, two signed eigenoptions give linear-time coverage while the primitive walk and a pair of point options take exponential time. A reset mechanism shows why global initiation alone can fail.

Lean checks the spectral and conditional hitting-time arguments. The paper derives the model-specific hypotheses and distinguishes the worst individual median from joint coverage.

A counterexample invalidated an earlier mean bound. A uniform two-decision success probability gives the stated median bound of sixteen. The Lean proof uses this corrected premise.

The initial model-generated research draft preceded this review. Its exact solver and inference provider are unconfirmed. OpenAI Codex prepared the release and checked the formalization. Separate GPT-6.2 Sol review examined the mathematical claims, the primary sources and the literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.

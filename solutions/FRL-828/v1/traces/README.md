# Research record · FRL-828

[Question, revision 1](../../../../questions/FRL-828/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

A clipped projected Bellman iteration can cycle even with a unique fixed point. Fixed-behavior linear evaluation admits exact stability tests for two target-network models. General control with changing behavior remains open.

Lean checks the algebraic witnesses and conditional inequalities. The manuscript proves the stability criteria and the sampled convergence and nonconvergence results under specified schedules.

The review separated population and sampled dynamics. The stochastic guarantee includes an explicit product of mixing time and step size required by the cited convergence theorem.

The initial model-generated research draft preceded this review. Its exact solver and inference provider are unconfirmed. OpenAI Codex prepared the release and checked the formalization. Separate GPT-6.2 Sol review examined the mathematical claims, the primary sources and the literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.

# Research record · FRL-793

[Question, revision 1](../../../../questions/FRL-793/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Replay count alone cannot predict rank or optimality. In a two-action problem, the parity of replay counts selects between different limiting policies. For a shared ReLU network, sufficiently scaled and well-conditioned initial features permit convergence with both layers trained.

Lean checks the two-action updates, the exact basin split, the lasting-correction criterion, a finite-horizon recovery bound, pathwise delay and rebalancing estimates, and a sufficient convergence theorem for shared features. The paper develops the stochastic limits, local stability beyond balanced rows and further control examples.

Two independent reviews checked the revised examples, including the distinction between a fixed regression target and repeated control backups. The replay criterion must be strict. The positive convergence results specify the initialization, coverage and step conditions. No universal minimum regularizer is claimed.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.

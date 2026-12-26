# Research record · FRL-799

[Question, revision 1](../../../../questions/FRL-799/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Conditional prediction gives approximate sampling with fifth-power dependence on prefix distortion for finite classes. Exact leaf queries attain the optimal linear order in the small-class regime. A cutting-plane argument covers log-concave conditional models with a parameter margin.

Lean checks trial probabilities, population and cost inequalities, support and prediction tests and the geometric cut. The manuscript supplies the process arguments, lower-bound construction and computational reductions. The full minimax crossover and general oracle efficiency remain open.

The pinned paper already attains square-root dependence on log class size. The revised argument compares the distortion exponents under the same oracle model. It also charges errors at any sibling of a sampled prefix and specifies the exact arithmetic used by the softmax example.

An earlier model-generated draft informed this submission. Its solver and inference provider are unconfirmed. OpenAI Codex developed the revised results and wrote the formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.

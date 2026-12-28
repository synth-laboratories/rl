# Research record · FRL-795

[Question, revision 1](../../../../questions/FRL-795/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

No. On a stream of one-state tasks a flattened network learns to use the latest reward, while attention without positions loses its order. On a later four-state task a trained head needs growing exposure for a fixed gain. A fresh head at the same learning rates needs bounded exposure.

Lean checks the arbitrary-depth symmetry, exact scalar variation costs, interpolation, the pathwise comparison with two-layer gradient descent and the passage constant under explicit estimates. The paper proves the stochastic bounds, proves those estimates and develops the recurrent, control and shift results.

The comparison scores the updated buffer at every step. The reversal holds under explicit conditions on task lengths and movement. It refutes a universal ranking. The attention training theorem uses the paper’s printed row normalization. It makes no universal claim for Adam, positional encodings or other task families.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.

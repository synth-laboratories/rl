# Research record · FRL-791

[Question, revision 1](../../../../questions/FRL-791/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

In a two-key attention head, equal population losses can produce opposite stability. For pure plus kicks the manuscript gives three passage regimes and an order-m advantage for reassigning visits across m independent critical columns. It characterizes which column resets suffice for a uniform comparison on unseen contexts.

Lean proves finite-law contraction and passage bounds, including probability tending to one with divergent truncated mean at criticality. It also checks allocation inequalities, training convergence, the reset criterion and explicit rank witnesses. The manuscript proves the stochastic limit laws and the sharp scheduling asymptotics.

Both mathematical reviews checked the extended critical-tail and allocation proofs. The scheduling comparison uses independent streams and first hits. Gaussian kicks in the mixed-direction result act on one missing pair. The examples give existence results under specified training laws.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.

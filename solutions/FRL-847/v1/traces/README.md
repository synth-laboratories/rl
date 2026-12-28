# Research record · FRL-847

[Question, revision 1](../../../../questions/FRL-847/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

Delete each state-action row with several possible successors, one at a time. For n states the remaining rows must supply n independent discounted edge vectors, using each row at most once. This test is necessary and sufficient at every discount strictly between zero and one.

Lean proves the graph criterion and the space of preserving additions using optimal discounted state-action marginals. The paper explains the policy interpretation and proves dimension, experiment design and stability results, including a sharp worst-case count of n² deterministic experiments.

The reviews checked stochastic rows with zero entries, initial laws and ties, the classical independent-transversal argument, the ordering of repeated observations, and stability across repeated changes to cycles. Experiment counts use complete information in each experiment. Human review is pending.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. OpenAI GPT-6.2 Sol also contributed to the quantitative stability proof. Human technical review is pending. We make no priority claim.

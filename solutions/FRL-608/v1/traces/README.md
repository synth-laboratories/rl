# Research record · FRL-608

[Question, revision 1](../../../../questions/FRL-608/v1/) · [Proof](../manuscript.md) · [Verification](../review/verification.json) · [Stage record](research.json)

A horizon-dependent optimization gives matching bounds on every forest, on stars of cliques and on bipartite graphs once the observation scale reaches log K. For a single star it identifies the exact logarithmic correction to the cost of using the hub. Different graphs with identical action counts and independence numbers can have different rates.

Eldowa and coauthors already credit Chen, He and Zhang for the worst-graph conclusion. Lean checks the star rate through a recursive learner and finite comparisons against fixed actions, plus general bounds given observation prices and sampling conditions. The manuscript connects the coin experiments to oblivious losses and derives the graph classes. Some individual graphs remain outside the matching regimes.

Independent checks compared chronological losses with streams read only on observation, including repeated and overlapping sensor rows. They also tested the horizon cap, integer cutoffs and the effect of selecting sensors adaptively. The result retains self-loops and a fixed known graph.

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission. Human technical review is pending. We make no priority claim.

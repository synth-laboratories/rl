# What is the exact logarithmic factor in minimax regret for strongly observable undirected feedback graphs?

FRL-608 · Submission 1 · 27 December 2026 · **The upper logarithm is sharp for the worst graph. A revealing hub changes the rate.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

A horizon-dependent optimization gives matching bounds on every forest, on stars of cliques and on bipartite graphs once the observation scale reaches log K. For a single star it identifies the exact logarithmic correction to the cost of using the hub. Different graphs with identical action counts and independence numbers can have different rates.

Eldowa and coauthors already credit Chen, He and Zhang for the worst-graph conclusion. Lean checks the star rate through a recursive learner and finite comparisons against fixed actions, plus general bounds given observation prices and sampling conditions. The manuscript connects the coin experiments to oblivious losses and derives the graph classes. Some individual graphs remain outside the matching regimes.

## Question

[**What is the exact logarithmic factor in minimax regret for strongly observable undirected feedback graphs?**](../../../questions/FRL-608/v1/) · Revision 1

Khaled Eldowa, Emmanuel Esposito, Tommaso Cesari, Nicolò Cesa-Bianchi. [On the Minimax Regret for Online Learning with Feedback Graphs](https://arxiv.org/pdf/2305.15383v2#page=10). Section 6, Conclusions and Future Work, p. 10.

## Evidence

Lean 4.24.0 checked 146 declarations. The featured theorem is `SideObservation.sharp_star`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.

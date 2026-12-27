# What is the complexity of minimal multidimensional Markov reward dimension and the tight scalar-Markov approximation regret for MORL and risk-sensitive tasks?

FRL-761 · Submission 1 · 27 December 2026 · **Testing two reward coordinates is NP-complete on explicit menus. Vertex utilities determine the exact loss of using one scalar.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Two rewards already make exact policy selection NP-complete to test. A single scalar can guarantee the best utility floor at any occupancy vertex. With k objectives in the unit interval, the largest loss for max-min welfare is 1 − 1/k.

Lean checks the three coloring equivalences, the vertex guarantee under exposed-face hypotheses, the max-min bound and risk inequalities. The paper supplies the MDP embedding, computational classification, continuum geometry and stochastic constructions. The geometric threshold hardness has classical precedents.

## Question

[**What is the complexity of minimal multidimensional Markov reward dimension and the tight scalar-Markov approximation regret for MORL and risk-sensitive tasks?**](../../../questions/FRL-761/v1/) · Revision 1

Joar Skalse, Alessandro Abate. [On the limitations of Markovian rewards to express multi-objective, risk-sensitive, and modal tasks](https://proceedings.mlr.press/v216/skalse23a/skalse23a.pdf#page=8). Section 7, p. 8.

## Evidence

Lean 4.24.0 checked 27 declarations. The featured theorem is `FrontierRL.Dimensions.paretoIff`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.

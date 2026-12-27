# Can an oracle-efficient algorithm achieve minimax-optimal regret in known-structure Factored MDPs, and what are the exact arbitrary-graph and unknown-structure lower bounds?

FRL-767 · Submission 1 · 27 December 2026 · **An exact planner reaches the flat-log rate. Acyclic graphs can force an extra dimension cost.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The manuscript separates logarithms of the full state count from logarithms of the compact model size. It gives an exact planning reduction, a one-log bound for candidate scopes, matching candidate-count dependence on a hidden-scope family and an arbitrary-graph minimax calculation with explicit approximation error.

Lean proves the reachability game gap, product estimates, selected-bin accounting, capped Hellinger inequality, prediction obstruction and finite minimax bounds. The manuscript supplies concentration, the circuit implementations and the computational resource analysis.

## Question

[**Can an oracle-efficient algorithm achieve minimax-optimal regret in known-structure Factored MDPs, and what are the exact arbitrary-graph and unknown-structure lower bounds?**](../../../questions/FRL-767/v1/) · Revision 1

Aviv Rosenberg, Yishay Mansour. [Oracle-Efficient Regret Minimization in Factored MDPs with Unknown Structure](https://proceedings.neurips.cc/paper_files/paper/2021/file/5c936263f3428a40227908d5a3847c0b-Paper.pdf#page=9). Section 6, Theorem 3 and open questions, p. 9.

## Evidence

Lean 4.24.0 checked 136 declarations. The featured theorem is `FactoredExperiment.adaptive_hellinger`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.

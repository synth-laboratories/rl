# What is the optimal dimension-dependent regret–query frontier for safe learning under irreversible multichain dynamics, and does sublinear counterfactual regret survive without an exact OOD oracle?

FRL-776 · Submission 1 · 27 December 2026 · **A bounded domain gives a sharp dimension exponent. Unbounded diameter can force linear loss.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The manuscript matches regret and query rates at fixed fractions below full querying, gives the balanced power 2n/(2n+1) at fixed positive parameters, and characterizes every budget by finite optimization and a limit. It treats additive distance errors, offline examples and specific advice and warning models.

Lean proves finite regret and query duality, the posterior information bound, witness and conditional-cost estimates, clock coupling and rate inequalities, and the balanced root calculation. The full learning experiments, VC cover, compactness of the strategy distributions and infinite-state reduction use manuscript arguments.

## Question

[**What is the optimal dimension-dependent regret–query frontier for safe learning under irreversible multichain dynamics, and does sublinear counterfactual regret survive without an exact OOD oracle?**](../../../questions/FRL-776/v1/) · Revision 1

Benjamin Plaut, Juan Liévano-Karim, Hanlin Zhu, Stuart Russell. [Safe Learning Under Irreversible Dynamics via Asking for Help](https://arxiv.org/pdf/2502.14043v4#page=18). Section 6.2, Theorem 10 and Corollary 11, pp. 16–17, and Section 7, pp. 18–19.

## Evidence

Lean 4.24.0 checked 136 declarations. The featured theorem is `MentorFrontier.regret_query_prices`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.

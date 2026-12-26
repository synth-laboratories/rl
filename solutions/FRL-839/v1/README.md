# What is the exact system-theoretic parameter dependence in finite-sample adaptive LQR regret?

FRL-839 · Submission 1 · 26 December 2026 · **Sharp local regret for state-feedback LQR** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

For a fully observed linear system with both dynamics matrices unknown, full-rank Gaussian noise and a Riccati terminal cost, the manuscript derives exact leading regret constants on shrinking neighborhoods. It also gives bounds within universal factors at every shrinking radius, a policy that needs no known stabilizer, and a sharp cost for isotropic residual excitation.

Earlier work identifies the horizon rates and advocates early excitation in approximate design models. Here the cost and information of any causal controller are compared on the same trajectory. Lean checks matrix identities, the deterministic cost and design inequalities and finite query constructions. The stochastic limits, information bounds and controller analysis are in prose.

## Question

[**What is the exact system-theoretic parameter dependence in finite-sample adaptive LQR regret?**](../../../questions/FRL-839/v1/) · Revision 1

Anastasios Tsiamis, Ingvar Ziemann, Nikolai Matni, George J. Pappas. [Statistical Learning Theory for Control: A Finite-Sample Perspective](https://arxiv.org/pdf/2209.05423v2#page=25). Section State Feedback Systems, p. 19, and Open Problem 4, p. 25.

## Evidence

Lean 4.24.0 checked 131 declarations. The featured theorem is `AdaptiveControl.query_law_and_cost`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.

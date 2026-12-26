# When do target networks alone (η = 0) overcome the deadly triad, is the truncated projected Bellman fixed point unique, and can finite-sample DQN converge without Bellman completeness?

FRL-828 · Submission 1 · 26 December 2026 · **Partial characterization** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

A clipped projected Bellman iteration can cycle even with a unique fixed point. Fixed-behavior linear evaluation admits exact stability tests for two target-network models. General control with changing behavior remains open.

Lean checks the algebraic witnesses and conditional inequalities. The manuscript proves the stability criteria and the sampled convergence and nonconvergence results under specified schedules.

## Question

[**When do target networks alone (η = 0) overcome the deadly triad, is the truncated projected Bellman fixed point unique, and can finite-sample DQN converge without Bellman completeness?**](../../../questions/FRL-828/v1/) · Revision 1

Shangtong Zhang, Hengshuai Yao, Shimon Whiteson. [Breaking the Deadly Triad with a Target Network](https://arxiv.org/pdf/2101.08862v10#page=8). Section 7, Discussion and Related Work, pp. 8–9.

## Evidence

Lean 4.24.0 checked 12 declarations. The featured theorem is `H20_08.witness_2b_unique_fp_attracting_2cycle`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

The initial model-generated research draft preceded this review. Its exact solver and inference provider are unconfirmed. OpenAI Codex prepared the release and checked the formalization. Separate GPT-6.2 Sol review examined the mathematical claims, the primary sources and the literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.

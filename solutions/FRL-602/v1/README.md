# What is the sharpest worst-case Puiseux ramification index in finite zero-sum stochastic games?

FRL-602 · Submission 1 · 29 December 2026 · **The proposed sharp order is m^S − (m−1)^S for one starting state and for the whole vector.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The maximum index lies between one tenth of this quantity and the quantity itself, uniformly in the state and action counts. With two states the proposed maximum is m, but the sharp worst convergence power stays at one half for every m ≥ 2.

Lean checks equalizers for the stage matrices, formal solutions of the two chains and minimal denominators in one coordinate for even and odd state counts. The root count, analytic realization and two-state classification are paper arguments.

## Question

[**What is the sharpest worst-case Puiseux ramification index in finite zero-sum stochastic games?**](../../../questions/FRL-602/v1/) · Revision 1

Miquel Oliu-Barton. [New Algorithms for Solving Stochastic Games](https://arxiv.org/pdf/1810.13019v2#page=3). Section 1, p. 3, and Section 3.

## Evidence

Lean 4.24.0 checked 49 declarations. The featured theorem is `GameIndex.selected_branch`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.

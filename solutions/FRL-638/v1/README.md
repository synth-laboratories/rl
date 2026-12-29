# Do N-player closed-loop Nash equilibria of non-monotone mean-field games converge at a quantitative rate and select a canonical equilibrium?

FRL-638 · Submission 1 · 29 December 2026 · **Smooth games can converge arbitrarily slowly. Without common noise the proposed construction recovers every weak equilibrium law in the stated model.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The players read earlier choices from differences between groups. When drift vanishes on time intervals, missing common noise inside each gap can rule out even a strong equilibrium.

Lean checks incentive bounds on finite experiments and parts of the mathematical argument. The stochastic control and limit theorems use the manuscript.

## Question

[**Do N-player closed-loop Nash equilibria of non-monotone mean-field games converge at a quantitative rate and select a canonical equilibrium?**](../../../questions/FRL-638/v1/) · Revision 1

Daniel Lacker, Luc Le Flem. [Closed-loop convergence for mean field games with common noise](https://arxiv.org/pdf/2107.03273v1#page=4). Section 1, p. 4.

## Evidence

Lean 4.24.0 checked 96 declarations. The featured theorem is `FlowGames.deviation_bound`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.3 Astra)

**Compute** · OpenAI (inference), Synth Laboratories (remote verification)

OpenAI Codex developed the argument and formalization. GPT-6.3 Astra reviewed the scope against the primary sources. Two independent compiler runs checked the released file on Linux. Cited researchers have not been asked to endorse the submission.

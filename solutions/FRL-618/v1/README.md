# Do unregularized exact, categorical, or quantile distributional Q-learning converge in tabular control?

FRL-618 · Submission 1 · 26 December 2026 · **Convergence criteria and counterexamples** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

With a unique optimal policy, exact laws and unclipped categorical updates converge under the stated sampling conditions. Clipped C51 and sampled quantile regression can cycle almost surely in three states despite strict true action gaps. The limiting action gaps trace a six-sided polygon. A separate theorem gives point convergence for sampled policy evaluation.

Lean checks the population categorical and quantile counterexamples, pathwise convergence and obstruction results, and the switching-time calculation. The sampling, escape and scaling arguments are in the manuscript. Law averaging, location averaging and loss gradients have distinct guarantees. The results concern tabular updates.

## Question

[**Do unregularized exact, categorical, or quantile distributional Q-learning converge in tabular control?**](../../../questions/FRL-618/v1/) · Revision 1

Marc G. Bellemare, Will Dabney, Rémi Munos. [A Distributional Perspective on Reinforcement Learning](https://arxiv.org/pdf/1707.06887v1#page=5). Section 3, Proposition 2, p. 4, and Section 4.2, p. 5.

## Evidence

Lean 4.24.0 checked 54 declarations. The featured theorem is `HardControl.clipped_control`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.

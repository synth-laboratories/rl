# What is the sharp minimax regret and safety-margin scaling under instantaneous hard state-and-action constraints with zero fatal violations?

FRL-777 · Submission 1 · 27 December 2026 · **The printed conditions allow linear regret. Scaling safe plans and observing their uncertain costs gives a matching rate up to logarithms.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

The manuscript proves a linear worst case under the cited preprint’s displayed conditions, gives a stochastic obstruction for the stated matrix interpretation, and matches rates under additional assumptions on repairing plans and observing costs. It characterizes learnability for fixed finite lists with common supports and Gaussian reports.

Lean checks the geometry, indistinguishability and testing estimates, safety repair, likelihood and matrix bounds, finite-tree comparisons, grouped regret calculations and finite-list recursion. Continuous observations, coverage arguments for the confidence sets and the full adaptive learning experiments are treated in the manuscript.

## Question

[**What is the sharp minimax regret and safety-margin scaling under instantaneous hard state-and-action constraints with zero fatal violations?**](../../../questions/FRL-777/v1/) · Revision 1

Ming Shi, Yingbin Liang, Ness Shroff. [A Near-Optimal Algorithm for Safe Reinforcement Learning Under Instantaneous Hard Constraints](https://arxiv.org/pdf/2302.04375v1#page=9). Section 1.1, p. 2, and Section 4.1, Theorems 1–3 and Conjecture, pp. 8–9.

## Evidence

Lean 4.24.0 checked 154 declarations. The featured theorem is `HardStateSafety.hard_risk_rate`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature and prepared the editorial notes. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.

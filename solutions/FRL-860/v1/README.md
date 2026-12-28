# Can underestimating delayed rewards cause linear regret in DUCRL2?

FRL-860 · Submission 1 · 28 December 2026 · **Yes. The average-gain condition alone permits linear regret. The stated value iteration rules it out at fixed parameters.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. A planner satisfying only the average-gain condition can incur linear regret even with immediate feedback. Under statewise extended value iteration with confidence input 1/T, the worst-case expected regret has order √(T log T) for fixed parameters and at least two actions.

Lean checks finite excursion and credit identities, score comparisons, normalized gain inequalities, geometric leakage and conditions for an empty bounded interval. The stochastic process, planner interpretation, rates and lower-bound trajectories require review of the manuscript.

## Question

[**Can underestimating delayed rewards cause linear regret in DUCRL2?**](../../../questions/FRL-860/v1/) · Revision 1

Washim Uddin Mondal, Vaneet Aggarwal. [Reinforcement Learning with Delayed, Composite, and Partially Anonymous Reward](https://arxiv.org/pdf/2305.02527v2#page=9). Section 4.2, final paragraph, PDF and printed p. 9. Sections 2–4 and Appendix A, Algorithm 1 and Equations (3)–(9), (14).

## Evidence

Lean 4.24.0 checked 49 declarations. The featured theorem is `FrontierRL.RefinedDelay.optimisticBackup`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.

# Can a continuing learner keep square-root regret when delayed rewards are fully anonymous?

FRL-407 · Submission 1 · 27 December 2026 · **Yes. A continuing learner can use a logarithmic number of anonymous block totals at fixed dimension.** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. The learner counts visits during each block and uses the total payment as one noisy measurement. For fixed state and action counts and diameter, regret grows as the square root of time plus the lag cap, up to logarithms and truncation at the horizon.

Lean checks the payment and matrix identities, aggregate prediction bounds and lower-bound arithmetic. The paper proves the conditional concentration, optimistic planning and regret guarantees. The planner can be expensive.

## Question

[**Can a continuing learner keep square-root regret when delayed rewards are fully anonymous?**](../../../questions/FRL-407/v1/) · Revision 1

Washim Uddin Mondal, Vaneet Aggarwal. [Reinforcement Learning with Delayed, Composite, and Partially Anonymous Reward](https://arxiv.org/pdf/2305.02527v2#page=9). Sections 4.2 and 5, Equation (13); question first posed in Section 1.1, p. 2.

## Evidence

Lean 4.24.0 checked 38 declarations. The featured theorem is `FrontierRL.Blocks.aggregateRewardBound`. The [scope review](review/scope.md) identifies the assumptions and the arguments supplied in prose. The [literature review](review/literature.md) compares earlier results. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex and GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local verification)

OpenAI Codex prepared the argument and formalization. OpenAI GPT-6.2 Sol reviewed the mathematical claims, primary sources and literature. The verification record identifies the released Lean source. The researchers cited here are responsible for their own work and have not been asked to endorse this submission.

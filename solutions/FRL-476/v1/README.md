# Can a delayed-feedback bandit learn with only a few tracking slots?

FRL-476 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. If the current delay is announced before each play, the learner reaches the target regret bound with any positive number of tracking slots. It can run without knowing the horizon or total delay.

Lean checks both bandit bounds, including the constant 141 for arbitrary capacity. The learner keeps admitted observations until release. The case with unknown current delays remains separate.

## Question

[**Can a delayed-feedback bandit learn with only a few tracking slots?**](../../../questions/FRL-476/v1/) · Revision 1

Alexander Ryabchenko, Idan Attias, Daniel M. Roy. [Capacity-Constrained Online Learning with Delays: Scheduling Frameworks and Regret Trade-offs](https://arxiv.org/pdf/2503.19856v2#page=15). Section 6, small-capacity question; Table 2 on p. 5 and Table 6 on p. 15 (PDF p. 15).

## Evidence

The main declaration is `FrontierRL.Slot476.Lanes.arbitrary_capacity`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

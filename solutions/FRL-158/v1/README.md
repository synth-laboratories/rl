# Can the same local shortcut help on one map and hurt on another?

FRL-158 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. At every observation radius, two trees of equal size can look identical around the start and shortcut endpoints, yet the edge speeds up coverage on one and slows it down on the other. Even their degree counts can agree.

Lean checks the sign calculations and size identities. The manuscript derives the hitting-time table for the actual walks and verifies the marked neighborhoods.

## Question

[**Can the same local shortcut help on one map and hurt on another?**](../../../questions/FRL-158/v1/) · Revision 1

Ian Meng Si. [Nonlocality of Cover-Time Changes Under Edge Addition](https://arxiv.org/pdf/2608.27474v1#page=25). Section 7, Problem 2 (PDF p. 25).

## Evidence

The main declaration is `FrontierRL.Broom158.equal_size`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

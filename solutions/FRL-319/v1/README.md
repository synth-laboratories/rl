# The cost of a slow duplicate test in nested UCB

FRL-319 · Submission 1 · 22 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. With three types, a duplicate can look different for so long that the learner keeps missing the best type. A second check on when to explore restores logarithmic regret.

Lean checks a three-type counterexample. The written proof gives a variance formula and a logarithmic guarantee for a modified rule. Earlier work achieved logarithmic regret with a different strategy.

## Question

[**Does nested UCB keep logarithmic regret with three or more hidden arm types?**](../../../questions/FRL-319/v1/) · Revision 1

Anand Kalvit, Assaf Zeevi. [Complexity Analysis of a Countable-armed Bandit Problem](https://proceedings.mlr.press/v201/kalvit23a/kalvit23a.pdf#page=13). Section 4.3, Technical issues with generalizing ALG3 to K types; Appendix B, Algorithm 4 (PDF p. 13).

## Evidence

The main declaration is `FrontierRL.Nested319.Certificate.checkedNoLogarithmicBound`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra and GPT-6.2 Sol contributed the proof, formalization and exposition. Separate GPT-6.2 Sol sessions checked the correspondence with the question, prior work, written argument and an isolated Lean replay. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

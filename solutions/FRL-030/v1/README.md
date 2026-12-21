# Greedy improvement can fail after repeated excursions

FRL-030 · Submission 1 · 21 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

**Disproof.** A four-state example makes the unique greedy policy worse than the baseline for any interior choice of discount and switching probabilities. Even the target can be uniquely greedy at the baseline.

One greedy deployment with exact values. The counterexample goes beyond failure of a sufficient inequality.

## Question

[**Can a greedy update after repeated excursions ever hurt the baseline?**](../../../questions/FRL-030/v1/) · Revision 1

Jiamin He, Mark Rowland, Zhaohan Daniel Guo, Hado van Hasselt, Diana Borsa. [Off-policy Learning with Excursion Policies](https://arxiv.org/pdf/2611.13275v1#page=5). §3.3, after Theorems 3.6 and 3.7 (PDF p. 5).

## Evidence

The main declaration is `FrontierRL.Excursion.checkedBadIteration`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra produced the research, formalization and exposition. GPT-6.2 Sol supplied a separate AI review. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

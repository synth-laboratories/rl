# Can a learner choose batches as efficiently with many arms as with two?

FRL-568 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. A learner that chooses when to see rewards can keep the same horizon factor as in the two-arm result. One constant works for any number of arms and every batch limit from 1 to T.

Lean checks the sample targets, simultaneous probability bound and expected regret inequality. The manuscript shows how truncating an actual batch gives the counts used in the formal statement.

## Question

[**Can a learner choose batches as efficiently with many arms as with two?**](../../../questions/FRL-568/v1/) · Revision 1

Hossein Esfandiari, Amin Karbasi, Abbas Mehrabian, Vahab Mirrokni. [Regret Bounds for Batched Bandits](https://cdn.aaai.org/ojs/16901/16901-13-20395-1-2-20210518.pdf#page=7). AAAI 2021, Section 8, PDF p. 7, printed p. 7346, final paragraph. The first located formulation is arXiv v2, Section 8, p. 12. The model is in Section 2, PDF p. 2. (PDF p. 7).

## Evidence

The main declaration is `FrontierRL.Grid568.adaptive_regret`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

# Can every fixed emphasis decay still permit unstable average-reward TD?

FRL-394 · Submission 1 · 22 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. For every fixed decay 0 < β < 1, one four-state example has an unstable mean update for every positive reward-rate gain. In a second example, the online estimates can diverge even with bounded traces and nearly identical policies.

Lean checks the mean counterexample and a separate sampled divergence theorem. The latter holds almost surely for Lebesgue-almost every initial estimate pair for each fixed deterministic schedule of sufficiently small, positive, nonincreasing steps with infinite sum. The zero pair stays fixed.

## Question

[**Can every fixed emphasis decay still permit unstable average-reward TD?**](../../../questions/FRL-394/v1/) · Revision 1

Jiamin He, Yi Wan, A. Rupam Mahmood. [The Emphatic Approach to Average-Reward Policy Evaluation](https://openreview.net/references/pdf?id=xY8QI5Gtx#page=7). Section 4, AETD as an extension of generalized ETD, following Eq. (6) (PDF p. 7).

## Evidence

The main declaration is `FrontierRL.Emphasis394.Certificate.checkedInstability`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra and GPT-6.2 Sol contributed the proof, formalization and exposition. Separate GPT-6.2 Sol sessions checked the correspondence with the question, prior work, written argument and an isolated Lean replay. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

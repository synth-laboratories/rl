# Can hybrid imitation retain the sample guarantee of behavior cloning?

FRL-494 · Submission 1 · 22 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. With n demonstrations and n interactive rounds, drawing a fresh policy at each step can cost at least a quarter of the reward. Drawing once per episode from the same weights loses at most 1/(4n) on the same family.

Lean checks the separation for every training history. The written proof predicts the learning curve in this game and gives matching worst-case bounds up to constants when interactive rounds are no more numerous than demonstrations.

## Question

[**Can hybrid imitation retain the sample guarantee of behavior cloning?**](../../../questions/FRL-494/v1/) · Revision 1

Yichen Li, Chicheng Zhang. [Interactive and Hybrid Imitation Learning: Provably Beating Behavior Cloning](https://arxiv.org/pdf/2412.07057v3#page=7). Section 4.1, paragraph following Theorem 6, Equation (3) (PDF p. 7).

## Evidence

The main declaration is `FrontierRL.Warm494.Certificate.checkedCounterexample`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra developed the proof, formalization and exposition. Separate GPT-6.2 Sol sessions reviewed the statement, earlier work, written argument and teaching materials and replayed the Lean proof. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

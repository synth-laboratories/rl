# When predicting actions preserves control

FRL-033 · Submission 1 · 21 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

**Characterization.** When actions are sampled independently of state, try merging each pair that responds differently to an action. Every optimum preserves control exactly when each such merger changes an action posterior. A second test covers arbitrary behavior policies.

The pair test extends to some state-dependent policies. A bound on the overlap of code distributions also covers near-optimal encoders.

## Question

[**When does information about past actions preserve optimal action values?**](../../../questions/FRL-033/v1/) · Revision 1

Kate Rakelly. [Learning and Analyzing Representations for Meta-Learning and Control](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2020/Archive/EECS-2020-224.pdf#page=25). Section 2.6, printed page 16 (PDF p. 25).

## Evidence

The main declaration is `FrontierRL.Inverse.checkedLag`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra developed the argument, formalization and exposition. A separate GPT-6.2 Sol reader assessed prior work and compared the source, formal statements and manuscript. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

# Local sampling bounds for truncated successor representations

FRL-276 · Submission 1 · 22 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. With known positive invariant weights, a singular value gap and enough independent samples per state, the sampling penalty need only compare neighbors. In a corridor, this can replace an exponential factor by a constant.

The proof assumes known invariant weights, independent samples per state and a singular value gap. Lean checks a conditional reduction and key lemmas. The paper applies matrix concentration and connects those lemmas to the sampled matrices.

## Question

[**Can local visitation imbalances control low-rank successor-measure error?**](../../../questions/FRL-276/v1/) · Revision 1

Bastien Dubail, Stefan Stojanovic, Alexandre Proutière. [Shift Before You Learn: Enabling Low-Rank Representations in Reinforcement Learning](https://arxiv.org/pdf/2509.05193v3#page=25). Appendix C.1, Dependence on the uniformity of the measure (PDF p. 25).

## Evidence

The main declaration is `FrontierRL.Successor.Certificate.checkedHighProbabilityReduction`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra and GPT-6.2 Sol contributed the proof, formalization and exposition. Separate GPT-6.2 Sol sessions checked the correspondence with the question, prior work, written argument and an isolated Lean replay. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

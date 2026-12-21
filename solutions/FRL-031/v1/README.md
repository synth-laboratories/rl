# One policy cannot match the whole arrival curve at the single-deadline rate

FRL-031 · Submission 1 · 21 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. Even with known dynamics, one policy learned from N full demonstrations can miss a point on the expert’s arrival curve by order (log N)/N in expectation.

The same policy must serve all times. The construction allows the state count and horizon to grow. Fixing one target layer in advance changes the question.

## Question

[**Can one policy match an expert’s visitation probabilities at every step?**](../../../questions/FRL-031/v1/) · Revision 1

Nived Rajaraman, Yanjun Han, Lin F. Yang, Kannan Ramchandran, Jiantao Jiao. [Provably Breaking the Quadratic Error Compounding Barrier in Imitation Learning, Optimally](https://arxiv.org/pdf/2102.12948v1#page=13). Section 6, future work (PDF p. 13).

## Evidence

The main declaration is `FrontierRL.Arrival.checkedNoConstant`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra produced the initial proof, follow-up analysis, formalization and paper. Separate GPT-6.2 Sol readers assessed the literature and proof. The record distinguishes these model-generated contributions from the original paper. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

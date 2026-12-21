# Six states separate row mixing from singular concentration

FRL-025 · Submission 1 · 21 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

**Disproof.** Six-state chains can mix exactly in three steps with a one-step squared row norm of 2 and arbitrarily large two-step singular concentration.

Unbounded separation at the first shift. The authors’ broader search for bounds under extra structure remains open.

## Question

[**Does a mixing bound control spectral concentration after twice as many steps?**](../../../questions/FRL-025/v1/) · Revision 1

Bastien Dubail, Stefan Stojanovic, Alexandre Proutière. [Shift Before You Learn: Enabling Low-Rank Representations in Reinforcement Learning](https://arxiv.org/pdf/2509.05193v1#page=56). Appendix G, discussion after the normal-chain bound (PDF p. 56).

## Evidence

The main declaration is `FrontierRL.Shift.checkedNoConstant`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra produced the research, formalization and exposition. GPT-6.2 Sol supplied a separate AI review. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

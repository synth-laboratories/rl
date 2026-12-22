# How many eigenoptions suffice to cover every state with termination sets?

FRL-452 · Submission 1 · 22 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

**Proof.** No finite library always suffices. With ternary weights and a fixed basis, every library can fail at a single state. When coverage is possible, the largest minimum grows linearly with the number of states.

Lean checks the exact minimum test, an impossible case at every discount, and a family needing exactly one entry per nonconstant direction. The broader real-weight comparison and the simple-spectrum extension are written arguments.

## Question

[**How many eigenoptions suffice to cover every state with termination sets?**](../../../questions/FRL-452/v1/) · Revision 1

Marlos C. Machado, André Barreto, Doina Precup, Michael Bowling. [Temporal Abstraction in Reinforcement Learning with the Successor Representation](https://jmlr.org/papers/volume24/21-1213/21-1213.pdf#page=40). Section 9.3, A Big Picture View of Combining Eigenoptions with the Option Keyboard, second paragraph (PDF p. 40).

## Evidence

The main declaration is `FrontierRL.Keyboard452.Certificate.checkedProgram`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra and GPT-6.2 Sol contributed the proof, formalization and exposition. Separate GPT-6.2 Sol sessions checked the correspondence with the question, prior work, written argument and an isolated Lean replay. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

# At which beliefs can a finite-block forgetting bound vanish?

FRL-302 · Submission 1 · 22 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

**Proof.** The rate can approach zero in two ways. The occupied components can have linearly dependent word probabilities. Or a missing state can avoid every occupied joint outcome and share each of its words with a state whose joint outcomes are disjoint from its own.

Lean checks the exact finite-block criterion, including beliefs on a face of the simplex. The formula for the envelope at positive values and the algorithms are written results.

## Question

[**At which beliefs can a finite-block forgetting bound vanish?**](../../../questions/FRL-302/v1/) · Revision 1

Prashant G. Mehta. [Duality Theory for Filter Stability in Hidden Markov Models](https://arxiv.org/pdf/2610.15085v1#page=28). Section 8.2, future-work item 2 (PDF p. 28).

## Evidence

The main declaration is `FrontierRL.Belief302.Certificate.checkedSingularSet`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra and GPT-6.2 Sol contributed the proof, formalization and exposition. Separate GPT-6.2 Sol sessions checked the correspondence with the question, prior work, written argument and an isolated Lean replay. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

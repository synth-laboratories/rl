# Does one label per item always pick the better binary classifier more often?

FRL-579 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. One label per fresh item beats a fixed odd group size above one at every matched budget in the binary model. This extends the earlier GameSetMatch case. In the broader vote model, the guarantee holds through 80% disagreement and this cap is sharp.

Lean checks the finite-budget conjecture, the sharp disagreement bound and nested odd majorities. The paper links the scoring rule to the formal trial law.

## Question

[**Does one label per item always pick the better binary classifier more often?**](../../../questions/FRL-579/v1/) · Revision 1

Florian E. Dorner, Moritz Hardt. [Don’t Label Twice: Quantity Beats Quality when Comparing Binary Classifiers on a Budget](https://arxiv.org/pdf/2402.02249v3#page=11). Section 5, Conjecture 1, p. 11, with the score distribution in §3.2 (PDF p. 11).

## Evidence

The main declaration is `FrontierRL.NoisyVotes.dorner_hardt`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

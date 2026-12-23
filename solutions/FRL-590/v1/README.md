# Can repeated votes reveal the better rater without any ground truth?

FRL-590 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. Repeated binary reports allow sublinear expected ranking loss at every fixed positive Poisson intensity. When that intensity falls with the number of items, the minimax expected loss per item vanishes exactly when the intensity times the square root of the item count diverges.

Lean checks the sparse binary comparison, including Pilliat’s two-worker example, and a lower bound for every Poisson intensity. The dense upper bound and the Gaussian and mixed designs use the written proof.

## Question

[**Can repeated votes reveal the better rater without any ground truth?**](../../../questions/FRL-590/v1/) · Revision 1

Emmanuel Pilliat. [Recovering Labels from Crowdsourced Data — An Optimal and Polynomial-Time Method](https://raw.githubusercontent.com/mlresearch/v291/main/assets/pilliat25a/pilliat25a.pdf#page=9). Section 3.2, conjecture following Proposition 4, p. 9. See also the ranking loss in Eq. (6). (PDF p. 9).

## Evidence

The main declaration is `FrontierRL.HiddenRank.uniform_sublinear`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

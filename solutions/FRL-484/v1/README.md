# Does the Bayesian regret game have a value for Dirichlet-product priors?

FRL-484 · Submission 1 · 23 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. With two states and two actions, committing to the prior first gives worst-case regret ¼. Committing to the policy first gives ½. Mixing the independent priors can erase the gap.

Lean checks both values for the two-decision example and the interval criterion. The written argument connects the criterion to general two-decision models with independent Dirichlet rows.

## Question

[**Does the Bayesian regret game have a value for Dirichlet-product priors?**](../../../questions/FRL-484/v1/) · Revision 1

Thomas Kleine Buening, Christos Dimitrakakis, Hannes Eriksson, Divya Grover, Emilio Jorge. [Minimax-Bayes Reinforcement Learning](https://proceedings.mlr.press/v206/buening23a/buening23a.pdf#page=5). Section 4, paragraph headed Open questions, with equation (7) on PDF p. 4 and Appendix A.2 equation (26) on PDF p. 12 (PDF p. 5).

## Evidence

The main declaration is `FrontierRL.RowGame484.game`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (Codex, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

OpenAI Codex produced the argument, formalization and exposition. The precise solver variant and inference usage were unavailable. Separate GPT-6.2 Sol sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

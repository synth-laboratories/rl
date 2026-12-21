# Modified cross-entropy converges in value with arbitrary greedy ties

FRL-024 · Submission 1 · 21 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. With exact evaluation and a divergent sum of nonnegative weights at each state, action values converge to the optimum even when the selected greedy action keeps changing.

The policy probabilities can cycle. The result concerns the modified update and the sufficient condition for optimal action values.

## Question

[**Do tied optimal actions prevent convergence of the modified actor?**](../../../questions/FRL-024/v1/) · Revision 1

Romain Laroche, Rémi Tachet des Combes. [Beyond the Policy Gradient Theorem for Efficient Policy Updates in Actor-Critic Algorithms](https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=4). §3.1 · conjecture after Theorem 3 (PDF p. 4).

## Evidence

The main declaration is `FrontierRL.MCE.checkedSufficiency`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra developed the mathematical argument and wrote the paper. GPT-6.2 Sol formalized the theorem. Separate GPT-6.2 Sol readers assessed the literature and proof. The record distinguishes these model-generated contributions from the original paper. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

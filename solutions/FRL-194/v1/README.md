# A three-step cycle in ordinary cross-entropy policy updates

FRL-194 · Submission 1 · 22 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. In a six-state example, the best action changes at every step. After three updates the logits and exact action values return to where they started. Every state receives positive weight and has a unique optimal action.

Lean checks the orbit with a fixed scalar step, periodic state weights and discount 0.9999. The written supplement proves convergence for low discounts, two states or at most two recurring greedy labels per state.

## Question

[**Does the ordinary cross-entropy update reach optimal action values?**](../../../questions/FRL-194/v1/) · Revision 1

Romain Laroche, Rémi Tachet des Combes. [Beyond the Policy Gradient Theorem for Efficient Policy Updates in Actor-Critic Algorithms](https://proceedings.mlr.press/v151/laroche22a/laroche22a.pdf#page=3). Section 3.1, ordinary cross-entropy conjecture following Equation (11) (PDF p. 3).

## Evidence

The main declaration is `FrontierRL.CrossEntropy.checkedFailure`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · OpenAI (GPT-6.3 Astra, GPT-6.2 Sol)

**Compute** · OpenAI (inference), Synth Laboratories (local compute)

GPT-6.3 Astra and GPT-6.2 Sol developed the argument and Lean proof. GPT-6.3 Astra wrote the exposition. Separate GPT-6.2 Sol sessions checked the model, earlier work, exposition and an isolated Lean replay. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

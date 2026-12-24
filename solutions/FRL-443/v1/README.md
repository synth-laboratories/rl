# Can regularized policy iteration preserve signed error cancellation after multiple evaluation steps?

FRL-443 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. A single universal 4-state, 2-action deterministic MDP with zero-mean period-2 evaluation errors refutes signed error cancellation for every finite evaluation depth m >= 2 (whereas m = 1 converges).

Lean checks the universal 4-state MDP, exact period-2 zero-mean errors, m = 1 convergence, and persistent suboptimality for every finite m >= 2.

## Question

[**Can regularized policy iteration preserve signed error cancellation after multiple evaluation steps?**](../../../questions/FRL-443/v1/) · Revision 1

Nino Vieillard, Tadashi Kozuno, Bruno Scherrer, Olivier Pietquin, Rémi Munos, Matthieu Geist. [Leverage the Average: an Analysis of KL Regularization in Reinforcement Learning](https://arxiv.org/pdf/2003.14089v5). .

## Evidence

The main declaration is `FrontierRL.RegularizedPI443.Certificate.checkedDisproofGeneral`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

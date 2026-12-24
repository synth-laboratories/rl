# Can REINFORCE with an exploration bonus learn from episode totals in polynomially many episodes?

FRL-594 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. A single deterministic, path-only controller driving exact full-score Euclidean softmax REINFORCE with an exploration bonus from episode totals learns an epsilon-optimal policy with probability at least 5/6 in polynomially many episodes on every finite tabular MDP.

Lean checks surgical laser isolation, steering accuracy, exploration coverage, shadow contraction, backward-induction readout, good-event probability, and the main polynomial-sample theorem.

## Question

[**Can REINFORCE with an exploration bonus learn from episode totals in polynomially many episodes?**](../../../questions/FRL-594/v1/) · Revision 1

Yonathan Efroni, Nadav Merlis, Shie Mannor. [Reinforcement Learning with Trajectory Feedback](https://arxiv.org/pdf/2008.06036v2). .

## Evidence

The main declaration is `FrontierRL.ReinforceBonus594.Certificate.checkedMainAffirmativeTheorem`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

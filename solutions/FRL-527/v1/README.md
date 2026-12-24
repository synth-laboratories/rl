# Do forward–backward representations converge under exact refitting?

FRL-527 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

No. On a 3-state cyclic MDP with rank r = 2 (and a 4-state, 2-action spanning-task extension), exact forward-backward refitting has no fixed points at all for any gamma in (0, 1) and follows an exact singleton period-6 limit cycle whose product G_k has period 3.

Lean checks the empty fixed-point theorem on the 3-cycle, the unique period-6 orbit with step size sqrt(3), the 4-state 2-action multi-action period-6 cycle with strict action maximization, and direct existential negation for every gamma in (0, 1).

## Question

[**Do forward–backward representations converge under exact refitting?**](../../../questions/FRL-527/v1/) · Revision 1

Chongyi Zheng, Royina Karegoudra Jayanth, Benjamin Eysenbach. [Can We Really Learn One Representation to Optimize All Rewards?](https://arxiv.org/pdf/2602.11399v2). .

## Evidence

The main declaration is `FrontierRL.ForwardBackward527.Certificate.checkedMainDisproof`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

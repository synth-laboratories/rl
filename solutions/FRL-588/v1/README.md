# Can hidden-reward exploration achieve a quadratic horizon cost with a known gap?

FRL-588 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. Damped time-homogeneous maximum-coverage exploration paired with dual-bound empirical-Bernstein VI achieves epsilon-optimal planning for a post-revealed reward with known gap rho in at most ceil(10^6 (H^2 S A / (rho epsilon)) log^3(e S A H / (rho epsilon delta))) episodes.

Lean checks the random-tape coupling, multiplicative AM-GM coverage exploration, universal policy-independent cumulative variance bound <= H^2, dual-bound width induction without per-step gap clipping, and main theorem.

## Question

[**Can hidden-reward exploration achieve a quadratic horizon cost with a known gap?**](../../../questions/FRL-588/v1/) · Revision 1

Jingfeng Wu, Vladimir Braverman, Lin F. Yang. [Gap-Dependent Unsupervised Exploration for Reinforcement Learning](https://proceedings.mlr.press/v151/wu22b/wu22b.pdf). .

## Evidence

The main declaration is `FrontierRL.GapHiddenReward588.Certificate.checkedMainResolutionFRL588`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

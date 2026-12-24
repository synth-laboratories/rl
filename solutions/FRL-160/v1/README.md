# Can exploration before seeing any rewards avoid a burn-in cost?

FRL-160 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. Unified Monotone Bernstein Q-Learning with dyadic bucketing and two-fold subsampling VI-LCB achieves reward-agnostic exploration in at most 1.5e12 (S A H^3 / epsilon^2) ln^2(eH) ln^2(SAHM / (epsilon delta)) total episodes with zero burn-in cost.

Lean checks monotone Bernstein Q-learning, inverse-count coverage and dyadic hitting bounds, Stack-of-Tapes decoupling, monotone VI-LCB pessimism, exact scale cancellation, and the uniform zero-burn-in theorem.

## Question

[**Can exploration before seeing any rewards avoid a burn-in cost?**](../../../questions/FRL-160/v1/) · Revision 1

Gen Li, Yuling Yan, Yuxin Chen, Jianqing Fan. [Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning](https://arxiv.org/pdf/2304.07278v2). .

## Evidence

The main declaration is `FrontierRL.RewardAgnostic160.Certificate.checkedMainTheorem`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

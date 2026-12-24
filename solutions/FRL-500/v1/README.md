# When does offline forward-KL learning leave the fast-rate regime?

FRL-500 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Offline forward-KL learning achieves the sharp three-regime minimax rate M = min(1, sqrt(CSA/n), eta SAC^2/n) up to logarithmic factors, leaving the fast-rate regime at the exact crossover n ~ eta^2 C^3 SA.

Lean checks the three-regime upper bound, matching minimax lower bound, and exact fast-to-slow crossover scaling.

## Question

[**When does offline forward-KL learning leave the fast-rate regime?**](../../../questions/FRL-500/v1/) · Revision 1

Qingyue Zhao, Kaixuan Ji, Heyang Zhao, Quanquan Gu. [Fast Rates for Offline Contextual Bandits with Forward-KL Regularization under Single-Policy Concentrability](https://arxiv.org/pdf/2605.09214v3). .

## Evidence

The main declaration is `FrontierRL.ForwardKL500.Certificate.checkedSharpMinimaxRate`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

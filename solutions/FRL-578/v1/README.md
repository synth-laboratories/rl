# What is the regret exponent of policy gradient with two draws per update?

FRL-578 · Submission 1 · 24 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Both two-draw leave-one-out REINFORCE and two-draw group-mean centering obey the exact regret power law E[R_T] = Theta(T^(1 - Lambda / (K eta))) on every K-armed bandit (K >= 3) with strictly decreasing means and finite starvation constant Lambda.

Lean checks the warm-start and tube-survival bounds, ultrametric coupling, infinite-horizon ruin bound, regret-to-ruin reduction, and matching upper and lower regret exponents.

## Question

[**What is the regret exponent of policy gradient with two draws per update?**](../../../questions/FRL-578/v1/) · Revision 1

Siddharth Agrawal. [The Starvation Law for Softmax Stochastic Gradient Bandits](https://zenodo.org/records/25217284/files/bandit_sgb_28.pdf). .

## Evidence

The main declaration is `FrontierRL.TwoDrawPG578.Certificate.checkedMainRegretExponent`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.

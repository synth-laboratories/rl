# Can adversarially robust bandits attain the exact stochastic small-gap regret constant?

FRL-429 · Submission 1 · 25 December 2026 · **Lean checked** · Human review pending

[One-pager](summary.md) · [Paper](manuscript.md) · [Quiz and answers](exercise.md) · [Lean proof](lean/Solution.lean) · [Replay](../../../VERIFICATION.md)

Yes. For every K >= 2, an explicit anytime Best-of-Both-Worlds policy (Hybrid Ada-Tsallis + Monotone Epoch-Adaptive Log-Barrier FTRL) achieves adversarial regret <= 50 sqrt(K T) against all adaptive adversaries, O_{K,Delta}(log T) stochastic regret on every [0, 1]^K law, and exact small-gap Bernoulli leading constant <= 1/2.

Lean checks the Hybrid Ada-Tsallis and epoch-adaptive log-barrier FTRL policy, adversarial O(sqrt(K T)) regret against adaptive adversaries, logarithmic stochastic regret, the exact 1/2 small-gap Bernoulli constant, and the combined Best-of-Both-Worlds main theorem.

## Question

[**Can adversarially robust bandits attain the exact stochastic small-gap regret constant?**](../../../questions/FRL-429/v1/) · Revision 1

Julian Zimmert, Yevgeny Seldin. [Tsallis-INF: An Optimal Algorithm for Stochastic and Adversarial Bandits](https://arxiv.org/pdf/1807.07623v6). .

## Evidence

The main declaration is `FrontierRL.FRL429.main_theorem`. The [scope review](review/scope.md) compares the hypotheses and conclusions with the question. The [literature review](review/literature.md) gives earlier results and limits of the search. Priority remains unestablished.

[Check log and axioms](review/verification.json) · [Provenance](provenance.json) · [Research record](traces/) · [Checksums](SHA256SUMS) · [Corrections](../../../CONTRIBUTING.md)

## Credits

**Model design** · Google (Gemini 4 Neon, Antigravity)

**Compute** · Google (inference), Synth Laboratories (local compute)

Google Antigravity (Gemini 4 Neon XHigh) produced the argument, formalization and exposition. Separate Gemini 4 Neon XHigh sessions checked scope, earlier work and exposition and replayed the Lean declarations. The listed researchers posed the underlying question. This submission makes no claim of their endorsement.
